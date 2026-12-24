//! Offline-testable process-image boundary. Drivers supply stable buffers,
//! supervisor metadata and a conservative relative clock bound.
use super::{
    io::{Frame, Wire},
    Image, Op, Task,
};

pub const DOMAIN_MAX: usize = 4096;

#[derive(Clone, Copy, Debug)]
pub struct Packet<'a> {
    pub bytes: &'a [u8],
    pub session: u32,
    pub sequence: u32,
    /// Producer-clock timestamp of the sample, relative to a shared epoch.
    pub sampled_us: u64,
    pub healthy: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Expected {
    pub session: u32,
    pub sequence: u32,
    pub nominal_us: u64,
    pub read_us: u64,
    pub skew_us: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LinkFault {
    Missing,
    Health,
    Session,
    Sequence,
    Timestamp,
    Future,
    Age,
}

/// Convert a packet for one designated generation to a trusted snapshot field.
/// Timestamp equality assumes a common period and an exact producer release
/// label. Include sampling uncertainty in the relative clock envelope.
pub fn receive(packet: Option<Packet<'_>>, expected: Expected) -> Result<Frame<'_>, LinkFault> {
    let p = packet.ok_or(LinkFault::Missing)?;
    if !p.healthy {
        return Err(LinkFault::Health);
    }
    if p.session != expected.session {
        return Err(LinkFault::Session);
    }
    if p.sequence != expected.sequence {
        return Err(LinkFault::Sequence);
    }
    if p.sampled_us != expected.nominal_us {
        return Err(LinkFault::Timestamp);
    }
    let age = expected.read_us as i128 + expected.skew_us as i128 - p.sampled_us as i128;
    if age < 0 {
        return Err(LinkFault::Future);
    }
    Ok(Frame {
        bytes: p.bytes,
        sequence: p.sequence,
        valid: true,
        age: u32::try_from(age).map_err(|_| LinkFault::Age)?,
    })
}

#[derive(Clone, Copy, Debug)]
pub struct Destination {
    /// Byte offset in the task's logical output image.
    pub logical: u8,
    /// Byte offset in the host-owned shadow process image.
    pub offset: u16,
    pub wire: Wire,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapFault {
    Size,
    Missing,
    Duplicate,
    Unknown,
    Type,
    Offset,
    Overlap,
    Value,
}

/// Half-open bit intervals match the definition in proofs/Domain.lean.
/// A u16 byte offset is widened before scaling, including at the boundary.
pub(super) struct Span {
    start: u32,
    stop: u32,
}
impl Span {
    fn new(offset: u16, wire: Wire) -> Result<Self, MapFault> {
        let (shift, bits) = match wire {
            Wire::Bit(i) if i < 8 => (u32::from(i), 1),
            Wire::Bit(_) => return Err(MapFault::Type),
            Wire::I16 => (0, 16),
            Wire::I32 => (0, 32),
        };
        let start = 8 * u32::from(offset) + shift;
        Ok(Self {
            start,
            stop: start + bits,
        })
    }
    pub(super) fn checked(
        q: super::Port,
        offset: u16,
        wire: Wire,
        width: usize,
    ) -> Result<Self, MapFault> {
        if q.bit != matches!(wire, Wire::Bit(_))
            || matches!(wire, Wire::I16) && (q.low < i16::MIN as i32 || q.high > i16::MAX as i32)
        {
            return Err(MapFault::Type);
        }
        let result = Self::new(offset, wire)?;
        if result.stop > 8 * width as u32 {
            return Err(MapFault::Offset);
        }
        Ok(result)
    }
    pub(super) fn marker(offset: u16, bit: u8, width: usize) -> Result<Self, MapFault> {
        let span = Self::new(offset, Wire::Bit(bit))?;
        if span.stop > 8 * width as u32 {
            return Err(MapFault::Offset);
        }
        Ok(span)
    }
    pub(super) fn separate(&self, offset: u16, wire: Wire) -> Result<(), MapFault> {
        let b = Self::new(offset, wire)?;
        if self.stop <= b.start || b.stop <= self.start {
            Ok(())
        } else {
            Err(MapFault::Overlap)
        }
    }
}

pub struct OutputPlan<'a> {
    width: usize,
    bindings: &'a [Destination],
}

impl<'a> OutputPlan<'a> {
    /// Validate once during setup, outside the cyclic thread. Every output
    /// must have exactly one binding. Unrelated physical bits are preserved.
    pub fn new(
        task: &Task<'_>,
        width: usize,
        bindings: &'a [Destination],
    ) -> Result<Self, MapFault> {
        if width == 0 || width > DOMAIN_MAX || bindings.len() > 128 {
            return Err(MapFault::Size);
        }
        let mut assigned = [false; 128];
        for (i, &dest) in bindings.iter().enumerate() {
            let q = task
                .code
                .iter()
                .find_map(|op| match op {
                    Op::Write(q, _) if q.at == dest.logical => Some(*q),
                    _ => None,
                })
                .ok_or(MapFault::Unknown)?;
            if assigned[q.at as usize] {
                return Err(MapFault::Duplicate);
            }
            assigned[q.at as usize] = true;
            let span = Span::checked(q, dest.offset, dest.wire, width)?;
            for other in &bindings[..i] {
                span.separate(other.offset, other.wire)?;
            }
        }
        for op in task.code {
            if let Op::Write(q, _) = op {
                if !assigned[q.at as usize] {
                    return Err(MapFault::Missing);
                }
            }
        }
        Ok(Self { width, bindings })
    }

    /// Build a separate shadow image. The driver owns atomic publication.
    /// On error the caller's destination bytes are unchanged.
    pub fn stage(&self, image: &Image, base: &[u8], shadow: &mut [u8]) -> Result<(), MapFault> {
        if base.len() != self.width || shadow.len() != self.width {
            return Err(MapFault::Size);
        }
        for dest in self.bindings {
            let from = dest.logical as usize;
            match dest.wire {
                Wire::Bit(_) if image[from] > 1 => return Err(MapFault::Value),
                Wire::I16 => {
                    let v = i32::from_le_bytes([
                        image[from],
                        image[from + 1],
                        image[from + 2],
                        image[from + 3],
                    ]);
                    if i16::try_from(v).is_err() {
                        return Err(MapFault::Value);
                    }
                }
                _ => {}
            }
        }
        shadow.copy_from_slice(base);
        for dest in self.bindings {
            let from = dest.logical as usize;
            let at = dest.offset as usize;
            match dest.wire {
                Wire::Bit(bit) => shadow[at] = (shadow[at] & !(1 << bit)) | (image[from] << bit),
                Wire::I16 => shadow[at..at + 2].copy_from_slice(&image[from..from + 2]),
                Wire::I32 => shadow[at..at + 4].copy_from_slice(&image[from..from + 4]),
            }
        }
        Ok(())
    }
}

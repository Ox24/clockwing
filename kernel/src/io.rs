//! Adapter for stable, host-owned process images. Never performs a bus call.
use super::{Image, Op, Stamp, Task};

#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub bytes: &'a [u8],
    pub sequence: u32,
    /// Conservative age at the common read point, including clock uncertainty.
    pub age: u32,
    /// The driver combines link status, completeness and synchronization health.
    pub valid: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Wire {
    Bit(u8),
    I16,
    I32,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub source: u8,
    pub offset: u16,
    pub wire: Wire,
}

impl Field {
    fn read(self, bytes: &[u8], bit: bool) -> Option<i32> {
        let buf = bytes.get(self.offset as usize..)?;
        match (self.wire, bit) {
            (Wire::Bit(b), true) if b < 8 => Some(((buf.first()? >> b) & 1) as i32),
            (Wire::I16, false) => Some(i16::from_le_bytes(buf.get(..2)?.try_into().ok()?) as i32),
            (Wire::I32, false) => Some(i32::from_le_bytes(buf.get(..4)?.try_into().ok()?)),
            _ => None,
        }
    }
}

/// One field per input, in declaration order. The independent supervisor provides
/// the expected generation. Missing fields or invalid driver status fail closed.
pub fn snapshot(
    task: &Task<'_>,
    expected: u32,
    start: u32,
    frames: &[Frame<'_>],
    fields: &[Field],
) -> (Image, Stamp) {
    let mut stamp = Stamp {
        expected,
        sequence: expected,
        start,
        ..Stamp::default()
    };
    if frames.len() > 32 {
        stamp.invalid = true;
        return ([0; 128], stamp);
    }
    for frame in frames {
        stamp.invalid |= !frame.valid;
        stamp.age = stamp.age.max(frame.age);
        if frame.sequence != expected {
            stamp.sequence = frame.sequence;
        }
    }
    gather(task, stamp, fields, |source| {
        Some(frames.get(source as usize)?.bytes)
    })
}

/// Each logical source can have a separate frame, or share one stable
/// process image after the host has checked its delivery metadata.
pub(super) fn gather<'b>(
    task: &Task<'_>,
    mut stamp: Stamp,
    fields: &[Field],
    bytes: impl Fn(u8) -> Option<&'b [u8]>,
) -> (Image, Stamp) {
    let mut image = [0; 128];
    let mut fields = fields.iter();
    for op in task.code {
        if let Op::Input(port) = op {
            match fields
                .next()
                .and_then(|f| f.read(bytes(f.source)?, port.bit))
            {
                Some(value) => port.write(&mut image, value),
                None => stamp.invalid = true,
            }
        }
    }
    stamp.invalid |= fields.next().is_some();
    (image, stamp)
}

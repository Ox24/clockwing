# A streaming unsigned integer decoder

[Run the example](https://ox24.github.io/clockwing/recovery.html) · [Source](decode.cw) · [Tests](decode.cwt) · [Round-trip theorem](RoundTrip.lean.inc)

The [encoder](../../programs/varint.cw) turns a 16-bit value into one to three bytes. The decoder takes one byte at a time. A first-byte marker lets a new integer interrupt an incomplete one.

## Format

Read groups of seven bits from least to most significant. A set high bit requests another byte. A complete integer uses the fewest possible bytes. A third byte can contain only the two remaining bits. This is a private format. In particular, the WebAssembly [integer encoding rules](https://webassembly.github.io/spec/core/binary/values.html) allow some redundant encodings that this example rejects.

| Bytes, hexadecimal | Returned tokens |
|---|---|
| `00` | `Done(0)` |
| `7F` | `Done(127)` |
| `80 01` | `More`, `Done(128)` |
| `AC 02` | `More`, `Done(300)` |
| `FF FF 03` | `More`, `More`, `Done(65535)` |
| `80 00` | `More`, `Overlong` |
| `80 80 04` | `More`, `More`, `Overflow` |

A return value of `Idle` means the byte was unmarked and no integer was open. The step still runs. Its state is private and is discarded on the next first marker. A timing or input fault triggers the entry fallback `Fault` and a whole-entry reset. This differs from a well-timed call that rejects the number with a normal `Overlong` or `Overflow` result.

## Execute and prove

Run from the root of a release kit. In a built checkout, omit `--kit`.

```sh
clockwing eval programs/varint.cw 'encode(300)'
clockwing eval projects/decoder/decode.cw 'decode(255,true)' 'decode(255,false)' 'decode(172,true)' 'decode(2,false)'
clockwing test projects/decoder/decode.cw projects/decoder/decode.cwt
clockwing verify programs/varint.cw --with projects/decoder/decode.cw
clockwing verify projects/decoder/decode.cw profiles/local.host --emit checked-decoder
python tools/review.py projects/decoder/decode.cw profiles/local.host checked-decoder/program.wasm
python tools/test_recovery.py --kit Recovery.test_round_trip
node research/decoder.mjs --kit --check
```

The previous integer never completes. The new one returns `Done(300)`. The test file also covers partial numbers, boundaries, surplus digits and calls after rejection.

The grouped verification checks each source. `Recovery.test_round_trip` appends a property relating the two programs to the generated Lean proof. `Codec.round_trip` identifies each definition by name in its original source. For each value and each decoder state satisfying the declared ranges, a completed encoder call supplies a length and bytes. Deliver exactly those bytes in order, mark only the first and the decoder finishes with the original value and a closed stream. The theorem includes unfinished prefixes. It assumes the byte transfer. It says nothing about a corrupt marker or a dropped byte.

The decoder is a sporadic entry. The 300 µs deadline is per byte, under a minimum separation of 500 µs. A minimum separation gives no upper bound on the time until a sender supplies another byte. A bound on the latency of a whole integer needs an upper bound on those gaps as well.

## Evidence

The [study](../../research/decoder.mjs) compares the native simulator, browser compiler and generated WebAssembly on all 65,536 values. There are 128 one-byte values, 16,256 two-byte values and 49,152 three-byte values. A second check in V8 enumerates all 4,210,816 terminal strings and every incomplete one- or two-byte prefix. The [record](../../research/results/decoder.json) includes the counter totals and binary digests. The [language guide](../../docs/recovery.md) explains the execution and memory bounds.

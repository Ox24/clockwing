/- Differential tests only. The proof checker separately uses kernel
   reduction over the source bytes. The harness executes no supplied code. -/
import Library
open ClockwingFront
def main (files : List String) : IO Unit := do
  for path in files do
    let bytes := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
    match Functions.units bytes with
    | none => IO.println "reject"
    | some images =>
      if images.all (fun i => owned i &&
        ClockwingIR.validLayout i.inputs i.outputs i.states i.code)
      then IO.println ("accept " ++ String.intercalate " " (images.map (toString ·.code.length)))
      else IO.println "layout error"

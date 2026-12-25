/- Differential experiment. The ordinary Lean evaluator reads JSON strings
   as data. This run measures agreement, it is not a kernel proof per row.
   The production review path uses the separate fixed ReviewCase theorem. -/
import Counterexample
import Lean.Data.Json

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a JSON lines file")
  let handle ← IO.FS.Handle.mk path .read
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let .ok json := Lean.Json.parse line | throw (IO.userError "invalid JSON")
    let .ok [src,test] := Lean.fromJson? (α := List String) json |
      throw (IO.userError "expected two buffers")
    let bytes := fun (s : String) => s.toUTF8.data.toList.map UInt8.toNat
    match ClockwingCase.inspect (bytes src) (bytes test) (ClockwingFront.key "hop") with
    | some slot => IO.println s!"slot {slot}"
    | none => IO.println "none"

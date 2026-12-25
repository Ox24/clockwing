/- Finite comparison with the native and browser compilers. Invoke the
   independent reader and encoder directly, without generated Lean code.
   This executable comparison makes no proof claim. -/
import Clockwing.Origin
open ClockwingFront ClockwingLower
set_option autoImplicit false

private def bytes (file : String) : IO (List Nat) := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toNat

def main (args : List String) : IO Unit := do
  let [dir, count] := args | throw (IO.userError "expected directory and pair count")
  let some pairs := count.toNat? | throw (IO.userError "expected a number")
  let some host := Host.read (← bytes "profiles/local.host") | throw (IO.userError "host")
  for i in [:pairs] do
    let path := s!"{dir}/{i}"
    let expected ← bytes (path ++ ".wasm")
    for mode in ["flat", "modules"] do
      let some image := Functions.read (← bytes (path ++ "-" ++ mode ++ ".cw")) |
        throw (IO.userError s!"{i} {mode} did not elaborate")
      unless owned image && Host.passes host image &&
             ClockwingIR.validLayout image.inputs image.outputs image.states image.code do
        throw (IO.userError s!"{i} {mode} failed admission")
      unless encode (lower (build image host)) == expected do
        throw (IO.userError s!"{i} {mode} different bytes")
  IO.println s!"{2*pairs} independent encodings agreed."

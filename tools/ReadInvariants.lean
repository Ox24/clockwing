/- The ordinary Lean evaluator inspects each proposed invariant and
   encodes the guest independently. No proof file is accepted from a case.
   This finite experiment does not run the kernel once per table. -/
import Clockwing.Origin
import Counterexample
import Invariants
import Lean.Data.Json
set_option autoImplicit false
open ClockwingFront ClockwingLower ClockwingLower.Logic ClockwingState

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected case directory")
  let handle ← IO.FS.Handle.mk (dir ++ "/cases.jsonl") .read
  let some host := Host.read (bytes (← IO.FS.readFile "profiles/local.host"))
    | throw (IO.userError "invalid example profile")
  let mut checked := 0
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let .ok json := Lean.Json.parse line | throw (IO.userError "invalid data")
    let .ok [src,suite] := Lean.fromJson? (α := List String) json |
      throw (IO.userError "expected two buffers")
    let some [image] := Functions.units (bytes src) | throw (IO.userError "invalid unit")
    let [(p,q)] := image.invariants | throw (IO.userError "missing pair")
    unless matchesAll image && owned image && Host.passes host image &&
        ClockwingIR.validLayout image.inputs image.outputs image.states image.code do
      throw (IO.userError s!"inconsistent image {checked}")
    let guest := (← IO.FS.readBinFile s!"{dir}/{checked}.wasm").data.toList.map UInt8.toNat
    unless encode (lower (build image host)) == guest do
      throw (IO.userError s!"different bytes {checked}")
    let mut row := ""
    for k in [0:3] do
      for b in [0:2] do
        let old : Values := fun _ => k
        let a : Values := fun _ => b
        let some pre := observation true p a old 0 [] image.code
          | throw (IO.userError "invalid entry marker")
        let some post := observation false q a old 0 [] image.code
          | throw (IO.userError "invalid commit marker")
        -- The body can specialize when the old state is restricted.
        -- Do not count a rejected input as a program transition.
        if pre = 0 then row := row ++ "-"
        else if pre = 1 && post = 1 then row := row ++ "+"
        else if pre = 1 && post = 0 then row := row ++ "!"
        else throw (IO.userError "non-Boolean predicate")
    let result := ClockwingCase.inspect (bytes src) (bytes suite) (key "hop")
    let witness := match result with
      | some slot => s!"{slot}"
      | none => "-"
    IO.println s!"{row} {witness}"
    checked := checked + 1

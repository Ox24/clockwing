/- Independent finite check of the source reader, deadlines and guest
   encoding. No external program or Lean source is taken from a case. -/
import Clockwing.GuestSharing
import Lean.Data.Json
set_option autoImplicit false
open ClockwingFront ClockwingLower ClockwingSharing

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private structure Trial where
  source : String
  tight : String
  late : String
deriving Lean.FromJson

private def parsed (s : String) : IO Image := do
  let src := bytes s
  let some i := ClockwingFront.read src | throw (IO.userError "missing entry")
  unless linked src i do throw (IO.userError "inconsistent entry")
  return i

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected case directory")
  let file ← IO.FS.Handle.mk (dir ++ "/cases.jsonl") .read
  let some h := Host.read (bytes (← IO.FS.readFile "profiles/local.host"))
    | throw (IO.userError "invalid profile")
  let mut serial := 0
  repeat
    let row ← file.getLine
    if row.isEmpty then break
    let .ok json := Lean.Json.parse row | throw (IO.userError "invalid row")
    let .ok t := Lean.fromJson? (α := Trial) json | throw (IO.userError "invalid trial")
    let i ← parsed t.source
    unless Host.passes h i && Host.passes h (← parsed t.tight) &&
        !(Host.passes h (← parsed t.late)) do throw (IO.userError s!"incorrect boundary {serial}")
    let guest := (← IO.FS.readBinFile s!"{dir}/{serial}.wasm").data.toList.map UInt8.toNat
    unless encode (lower (build i h)) == guest do throw (IO.userError s!"guest mismatch {serial}")
    serial := serial+1
  let .ok json := Lean.Json.parse (← IO.FS.readFile (dir ++ "/bad.json"))
    | throw (IO.userError "bad negative tests")
  let .ok bad := Lean.fromJson? (α := List String) json | throw (IO.userError "bad negative tests")
  for s in bad do
    if (Functions.units (bytes s)).isSome then throw (IO.userError s!"accepted {s}")
  IO.println s!"{serial} {bad.length}"

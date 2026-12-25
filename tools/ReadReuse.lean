/- Finite differential test. Parse the two source texts independently,
   check the proposed rows, compare every ordinary image by name, and
   compare the exact target bytes. Kernel checks are separate. -/
import Clockwing.GuestSharing
import Reuse
import Lean.Data.Json
set_option autoImplicit false
open ClockwingFront ClockwingLower ClockwingReuse ClockwingSharing

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def unitsOf (src : List Nat) : IO (List Image) := do
  let some images := Functions.units src | throw (IO.userError "cannot read units")
  return images

private def target (src : List Nat) (path : String) (h : Host) : IO Unit := do
  let some i := ClockwingFront.read src | throw (IO.userError "missing entry")
  unless linked src i && Host.passes h i do throw (IO.userError "unexpected refusal")
  let guest := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  unless encode (lower (build i h)) == guest do throw (IO.userError s!"guest mismatch {path}")

private structure Trial where
  source : String
  tokens : Nat
  count : Nat
  rows : List Nat
deriving Lean.FromJson

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected case directory")
  let file ← IO.FS.Handle.mk (dir ++ "/cases.jsonl") .read
  let some h := Host.read (bytes (← IO.FS.readFile "profiles/local.host"))
    | throw (IO.userError "invalid profile")
  let base := bytes (← IO.FS.readFile (dir ++ "/base.cw"))
  let xs ← unitsOf base
  let mut serial := 0
  repeat
    let row ← file.getLine
    if row.isEmpty then break
    let .ok json := Lean.Json.parse row | throw (IO.userError "invalid row")
    let .ok t := Lean.fromJson? (α := Trial) json | throw (IO.userError "invalid trial")
    let src := bytes t.source
    let ys ← unitsOf src
    if !t.rows.isEmpty then
      unless check base src xs ys t.tokens t.count t.rows do
        throw (IO.userError s!"invalid transfer {serial}")
    -- Try transferring the entry as well, even with identical headers.
    -- When no row was assigned, also try the first member.
    if check base src xs ys 145 6 [5] then
      throw (IO.userError s!"entry transferred {serial}")
    if t.rows.isEmpty && check base src xs ys 65 3 [0] then
      throw (IO.userError s!"unchanged module skipped {serial}")
    let mut equal := 0
    for old in xs do
      if ordinary old then
        if let some new := ys.find? (fun i => i.header.name == old.header.name) then
          if decide (new = old) then equal := equal+1
    target src s!"{dir}/{serial}.wasm" h
    IO.println s!"{serial} {ys.length} {t.rows.length} {equal}"
    serial := serial+1

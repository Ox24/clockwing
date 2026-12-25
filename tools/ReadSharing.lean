/- Finite translation experiment. Rebuild both variants from source and
   compare every instruction in the proposed ordinary expansion, the first
   violated promise and both guest files. This uses the ordinary Lean
   evaluator. LibraryProof.sharing is a separate kernel obligation. -/
import Clockwing.GuestSharing
import Lean.Data.Json
set_option autoImplicit false
open ClockwingFront ClockwingLower ClockwingLower.Logic ClockwingSharing

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def readPlan (source : String) (path : String) (h : Host) :
    IO Functions.Expansion := do
  let src := bytes source
  let some all := Functions.expandedUnits src | throw (IO.userError "cannot read units")
  unless all.all check do throw (IO.userError "invalid slot assignment")
  let some image := ClockwingFront.read src | throw (IO.userError "cannot read entry")
  let some p := entry src | throw (IO.userError "missing plan")
  unless linked src image && owned image && Host.passes h image &&
      ClockwingIR.validLayout image.inputs image.outputs image.states image.code do
    throw (IO.userError s!"invalid deployment {path}")
  let guest := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  unless encode (lower (build image h)) == guest do
    throw (IO.userError s!"guest mismatch {path}")
  return p

private def limits (dir : String) (h : Host) : IO Unit := do
  let .ok json := Lean.Json.parse (← IO.FS.readFile (dir ++ "/limits.json"))
    | throw (IO.userError "invalid limit test data")
  let .ok [exact,logical,physical] := Lean.fromJson? (α := List String) json
    | throw (IO.userError "expected exact case and two refusals")
  let p ← readPlan exact (dir ++ "/exact.wasm") h
  unless p.original.length == 1024 && p.program.code.length == 256 &&
      p.numbers.length == 1024 && p.numbers.getLast? == some 255 do
    throw (IO.userError "incorrect inclusive boundary")
  for over in [logical,physical] do
    if (Functions.expandedUnits (bytes over)).isSome || (ClockwingFront.read (bytes over)).isSome then
      throw (IO.userError "accepted an over-limit expansion")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected case directory")
  let file ← IO.FS.Handle.mk (dir ++ "/cases.jsonl") .read
  let some h := Host.read (bytes (← IO.FS.readFile "profiles/local.host"))
    | throw (IO.userError "invalid profile")
  limits dir h
  let mut count := 0
  repeat
    let row ← file.getLine
    if row.isEmpty then break
    let .ok json := Lean.Json.parse row | throw (IO.userError "invalid row")
    let .ok [left,right] := Lean.fromJson? (α := List String) json |
      throw (IO.userError "expected two sources")
    let old ← readPlan left s!"{dir}/{count}-old.wasm" h
    let p ← readPlan right s!"{dir}/{count}-new.wasm" h
    unless !old.enabled && p.enabled && decide (p.original = old.program.code) do
      throw (IO.userError s!"different ordinary expansion {count}")
    let mut failures := 0
    let mut shifted := 0
    for bit in [0:2] do
      for u in [0:5] do
        for v in [0:5] do
          let a : Values := fun i =>
            if i = 0 then Int.ofNat u - 2 else if i = 4 then Int.ofNat v - 2 else bit
          let s : Values := fun _ => 0
          let before := ClockwingCase.first a s 0 [] p.original
          let after := ClockwingCase.first a s 0 [] p.program.code
          unless before.bind (fun i => p.numbers[i]?) == after && before.isSome == after.isSome do
            throw (IO.userError s!"wrong failure site {count} {bit} {u} {v}")
          if before.isSome then failures := failures+1
          if before != after then shifted := shifted+1
    IO.println s!"{p.original.length} {p.program.code.length} {failures} {shifted}"
    count := count + 1

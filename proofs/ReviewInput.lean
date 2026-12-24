/- Independent proof entry. The three files are data. A command elaborator
   proposes literal values, and the proof module rechecks each proposal by
   kernel reduction. No compiler function or external text is evaluated. -/
import Clockwing.System
import Lean

open Lean Lean.Elab Lean.Elab.Command

deriving instance ToExpr for ClockwingIR.Binary
deriving instance ToExpr for ClockwingIR.Instr
deriving instance ToExpr for ClockwingIR.Field
deriving instance ToExpr for ClockwingFront.Header
deriving instance ToExpr for ClockwingFront.Owner
deriving instance ToExpr for ClockwingFront.Call
deriving instance ToExpr for ClockwingFront.Delay
deriving instance ToExpr for ClockwingFront.Image
deriving instance ToExpr for ClockwingFront.Channel
deriving instance ToExpr for ClockwingFront.Host

deriving instance ToExpr for ClockwingDispatch.Target
deriving instance ToExpr for ClockwingSystem.Config

namespace ClockwingReview

private def file (name : String) (limit : Nat) : IO (List Nat) := do
  let some path ← IO.getEnv name | throw (IO.userError s!"missing {name}")
  IO.FS.withFile path .read fun handle => do
    let bytes ← handle.read (limit+1).toUSize
    let more ← handle.read 1
    if more.size != 0 || bytes.size == 0 || bytes.size > limit then throw (IO.userError s!"bad size for {name}")
    return bytes.data.toList.map UInt8.toNat

private def literal {α : Type} [ToExpr α] (id : String) (a : α) : CommandElabM Unit := do
  let name := (← getCurrNamespace).str id
  liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] (ToExpr.toTypeExpr α)
                    (toExpr a) (.regular 1) .safe [name]))
  liftCoreM (enableRealizationsForConst name)

private def sample (i : ClockwingFront.Image) (suffix : String) : IO (Nat × List Nat) := do
  let mut start := 0
  let mut xs := i.inputs.map (fun x => min x.high (max x.low 0))
  if let some raw ← IO.getEnv ("CW_EXAMPLE" ++ suffix) then
    let some (x::rest) := (raw.splitOn ",").mapM String.toInt? | throw (IO.userError "bad sample")
    if x < 0 || x > 4294967295 || rest.length != i.inputs.length then
      throw (IO.userError "expected a snapshot offset followed by all input values")
    start := x.toNat
    xs := rest
  let mut data := List.replicate 128 0
  for f in i.inputs, x in xs do
    if x < f.low || x > f.high then throw (IO.userError "sample out of range")
    for off in [:f.width] do
      data := data.set (f.addr+off) ((x / 256^off) % 256).toNat
  return (start,data)

private def populate (suffix : String) : CommandElabM Unit := do
  let source ← file ("CW_SOURCE" ++ suffix) 65536
  let profile ← file ("CW_PROFILE" ++ suffix) 16384
  let object ← file ("CW_BINARY" ++ suffix) 65536
  let some image := ClockwingFront.read source | throwError "cannot read controller source"
  let some host := ClockwingFront.Host.read profile | throwError "cannot read host profile"
  unless ClockwingFront.Host.passes host image do throwError "schedule outside configured bounds"
  let plan := ClockwingFront.build image host
  let cut := image.code.length - (image.code.reverse.takeWhile ClockwingLower.Cut.free).length
  let limits := ClockwingLower.Transfer.validCaps plan cut
  let (start,data) ← sample image suffix
  if start > host.jitter then throwError "example start exceeds host jitter"
  literal "source" source
  literal "profile" profile
  literal "binary" object
  literal "image" image
  literal "host" host
  literal "listing" image.code
  literal "boundary" cut
  literal "front" limits.head
  literal "back" limits.tail
  literal "total" limits.pair
  literal "stampOffset" start
  literal "sampleBytes" data
  logInfo m!"Read {source.length} source, {profile.length} host and {object.length} module bytes."
  logInfo m!"{image.code.length} instructions, {image.owners.length} cells, {image.calls.length} instances."
  logInfo m!"Candidate guest limits {limits.head} before, {limits.tail} after, {limits.pair} jointly."

elab "#clockwing_input" : command => populate ""

elab "#clockwing_job" index:num : command => populate ("_" ++ toString index.getNat)

elab "#clockwing_config" : command => do
  let raw ← file "CW_SYSTEM" 16384
  let some cfg := ClockwingSystem.load raw | throwError "cannot read system manifest"
  unless cfg.target.loss < cfg.target.width && cfg.target.opcode > 0 do
    throwError "invalid processor supply or price"
  literal "manifest" raw
  literal "settings" cfg

end ClockwingReview

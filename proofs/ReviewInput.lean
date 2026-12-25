/- Independent proof entry. The three files are data. A command elaborator
   proposes literal values, and the proof module rechecks each proposal by
   kernel reduction. No compiler function or external text is evaluated. -/
import Clockwing.Events
import Clockwing.Miss
import Project
import Library
import Counterexample
import Lean

open Lean Lean.Elab Lean.Elab.Command

deriving instance ToExpr for ClockwingIR.Binary
deriving instance ToExpr for ClockwingIR.Instr
deriving instance ToExpr for ClockwingIR.Field
deriving instance ToExpr for ClockwingFront.Activation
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

/- Read only the fixed, frozen copies. Filenames are data and can never
   control module resolution or contribute text to a proof script. -/
elab "#clockwing_files" : command => do
  let manifest ← file "CW_MANIFEST" 16384
  let some labels := ClockwingProject.names manifest | throwError "invalid project manifest"
  let mut files : ClockwingProject.Files := []
  for i in [:labels.length] do
    let some name ← IO.getEnv s!"CW_NAME_{i}" | throwError "missing filename"
    let bytes ← file s!"CW_UNIT_{i}" 65536
    files := files ++ [(name.toUTF8.data.toList.map UInt8.toNat, bytes)]
  literal "manifest" manifest
  literal "files" files

elab "#clockwing_job" index:num : command => populate ("_" ++ toString index.getNat)

elab "#clockwing_config" : command => do
  let raw ← file "CW_SYSTEM" 16384
  let some cfg := ClockwingSystem.load raw | throwError "cannot read system manifest"
  unless cfg.target.loss < cfg.target.width && cfg.target.opcode > 0 do
    throwError "invalid processor supply or price"
  literal "manifest" raw
  literal "settings" cfg

elab "#clockwing_events" : command => do
  let raw ← file "CW_SYSTEM" 16384
  let some (cost,cfg) := ClockwingEvents.load raw | throwError "cannot read FIFO manifest"
  unless cfg.target.loss < cfg.target.width && cfg.target.opcode > 0 do
    throwError "invalid processor supply or price"
  literal "manifest" raw
  literal "setup" cost
  literal "settings" cfg

elab "#clockwing_mixed" : command => do
  let raw ← file "CW_SYSTEM" 16384
  let some (cost,cfg) := ClockwingMixed.load raw | throwError "cannot read mixed manifest"
  unless cfg.target.loss < cfg.target.width && cfg.target.opcode > 0 do
    throwError "invalid processor supply or price"
  literal "manifest" raw
  literal "setup" cost
  literal "settings" cfg

elab "#clockwing_miss" : command => do
  let raw ← file "CW_MISS" 16384
  literal "traceBytes" raw

/- A source-only review consumes no generated proof, host or executable.
   The three optional lists are values, never syntax. A fixed proof checks
   that the supplied context and writer choices are legal for the source. -/
private def numbers (key : String) (defaultValues : List Int) : IO (List Int) := do
  let some raw ← IO.getEnv key | return defaultValues
  if raw.isEmpty then return []
  if raw.length > 4096 then throw (IO.userError "overlong sample")
  let some values := (raw.splitOn ",").mapM String.toInt? |
    throw (IO.userError "expected comma-separated integers")
  return values

elab "#clockwing_contract" : command => do
  let raw ← file "CW_SOURCE" 65536
  let some image := ClockwingFront.read raw | throwError "cannot read controller source"
  let samples := image.inputs.map (fun x => min x.high (max x.low 0))
  let defaults := match image.code with
    | .clock _ :: _ => 0 :: samples
    | _ => samples
  let first ← numbers "CW_INITIAL" defaults
  let ctx ← numbers "CW_CONTEXT" []
  let choice ← numbers "CW_ALTERNATIVE" []
  unless first.length == defaults.length do throwError "wrong number of initial values"
  literal "source" raw
  literal "image" image
  literal "listing" image.code
  literal "sample" first
  literal "payloads" image.payloads
  literal "context" ctx
  literal "assignment" choice
  logInfo m!"Read {raw.length} source bytes."

/- All functions, including unused helpers and size specializations. Only
   literal data crosses the boundary. Unit keys name optional cold inputs.
   Neither a module name nor an input field is read as Lean syntax. -/
elab "#clockwing_library" : command => do
  let raw ← file "CW_SOURCE" 65536
  let some (doc, _) := ClockwingFront.Functions.document raw | throwError "cannot parse function library"
  let some plans := ClockwingFront.Functions.expandedUnits raw | throwError "cannot read function library"
  let images := plans.map ClockwingFront.Functions.Expansion.program
  unless 1 ≤ images.length && images.length ≤ 128 do throwError "expected 1 to 128 units"
  let [n] ← numbers "CW_ARG_COUNT" [0] | throwError "expected sample count"
  unless 0 ≤ n && n ≤ 128 do throwError "expected at most one sample per definition"
  let mut keys := []
  for j in [:n.toNat] do
    let some name ← IO.getEnv s!"CW_ARG_NAME_{j}" | throwError "missing sample name"
    let k := ClockwingFront.key name
    unless images.any (fun i => i.header.name == k) do
      throwError "unknown function or size for initial values"
    if keys.contains k then throwError "duplicate sample"
    keys := keys ++ [k]
  let mut examples := []
  for p in plans do
    let i := p.program
    let defaults := i.inputs.map (fun x => min x.high (max x.low 0))
    let k := i.header.name
    let mut args := defaults
    if keys.contains k then
      args ← numbers s!"CW_ARGS_{keys.idxOf k}" []
    unless args.length == i.inputs.length do throwError "wrong number of initial arguments"
    examples := args :: examples
    let history := match ClockwingFront.Functions.historyOf doc i.header with
      | none => ""
      | some depth => s!" history {depth}"
    let inv := if i.invariants.isEmpty then "" else s!" invariants {i.invariants.length}"
    let count := p.original.length - i.code.length
    let share := if count = 0 then "" else
      s!" reused {count} slots {String.intercalate "," (p.numbers.map toString)}"
    logInfo m!"Unit {i.header.name} {i.code.length} {i.states.length}{history}{inv}{share}."
  literal "source" raw
  literal "images" images
  literal "assignments" (plans.map ClockwingFront.Functions.Expansion.numbers)
  literal "listings" (images.map ClockwingFront.Image.code)
  literal "examples" examples.reverse
  logInfo m!"Read {raw.length} source bytes and {images.length} units."

/- The elaborator chooses only a proposed name and slot. The checker
   independently decodes both buffers again in the kernel. -/
elab "#clockwing_case" : command => do
  let raw ← file "CW_SOURCE" 65536
  let tests ← file "CW_TEST" 65536
  let some (doc, _) := ClockwingFront.Functions.document raw | throwError "cannot read source"
  let some [_, _, .body (_ :: command)] := ClockwingFront.Functions.Scan.read tests |
    throwError "expected one nonempty test"
  let some (.invoke id _, _) := ClockwingFront.Functions.Interfaces.external doc command |
    throwError "expected a function call"
  let some slot := ClockwingCase.inspect raw tests id |
    throwError "test did not reproduce an admitted final failure"
  literal "source" raw
  literal "suite" tests
  literal "target" id
  literal "slot" slot
  logInfo m!"Failure {id} {slot} from {raw.length} source bytes and {tests.length} test bytes."

end ClockwingReview

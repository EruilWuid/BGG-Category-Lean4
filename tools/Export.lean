import BGG
import Lean

/-! Inspect the constants imported by the public entry point.
The output includes compiler ranges, signatures and axiom dependencies.
Only project constants contribute to the public API and its reference graph. -/
open Lean Elab Command Meta

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.proofs false
set_option pp.universes false

private def declKind (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo d =>
    if isInstanceCore env ci.name then "instance"
    else if d.hints.isAbbrev then "abbrev" else "def"
  | .inductInfo _ => if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

private def publicName (n : Name) : Bool :=
  (`BGG).isPrefixOf n && !n.isInternalOrNum

private def entry (env : Environment) (modName : Name) (ci : ConstantInfo)
    (axs : Array Name) : Term.TermElabM (Option Json) := do
  let c := ci.name
  if !publicName c then return none
  let some r ← findDeclarationRangesCore? c | return none
  let signature ← PrettyPrinter.ppSignature c
  let used := ci.getUsedConstantsAsSet.toArray.filter fun n => publicName n && n != c
  let docs ← findSimpleDocString? env c
  return some <| Json.mkObj [
    ("name", toJson c.toString), ("module", toJson modName.toString),
    ("kind", toJson (declKind env ci)), ("line", toJson r.selectionRange.pos.line),
    ("start", toJson r.range.pos.line), ("end", toJson r.range.endPos.line),
    ("type", toJson (signature.fmt.pretty 100)), ("doc", toJson (docs.getD "")),
    ("uses", toJson ((used.qsort Name.lt).map Name.toString)),
    ("axioms", toJson (axs.map Name.toString))]

run_cmd do
  let folder := System.FilePath.mk "_build/lean"
  IO.FS.createDirAll folder
  let out ← IO.FS.Handle.mk (folder / "api.jsonl") .write
  let summary ← IO.FS.Handle.mk (folder / "modules.jsonl") .write
  let env ← getEnv
  let modNames := env.header.moduleNames
  for i in [:modNames.size] do
    let m := modNames[i]!
    unless (`BGG).isPrefixOf m do continue
    let info := env.header.moduleData[i]!
    let mut counted := 0
    let mut checked := 0
    for ci in info.constants do
      let axs ← collectAxioms ci.name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {ci.name}"
      checked := checked + 1
      if publicName ci.name && env.getModuleIdxFor? ci.name == some i then
        let some data ← liftTermElabM (entry env m ci axs) | continue
        out.putStrLn data.compress
        counted := counted + 1
    let imports := (info.imports.map fun dep => dep.module.toString).toList.eraseDups
    summary.putStrLn (Json.mkObj [
      ("module", toJson m.toString), ("declarations", toJson counted),
      ("constants", toJson checked), ("imports", toJson imports)]).compress
  out.flush
  summary.flush

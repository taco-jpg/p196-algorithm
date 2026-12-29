/* DATA-only reproduction entry. No filesystem, network, Lean, checker or subprocess call.
   This wrapper is supplied as a recipe; its component functions were evaluated for
   the saved current observations. This wrapper itself was not separately invoked. */
function reproduceSource241(files) {
  const source=files["draft/OneEightLow111FourCompleteSuccessor.lean.txt"];
  const audit=files["draft/OneEightLow111FourCompleteSuccessorAudit.lean.txt"];
  const code=[
    files["helpers/BUILD_FULL_LITERAL_AUDIT.js"],
    files["helpers/VERIFY_LITERAL_INTERFACE.js"],
    files["helpers/VERIFY_CURRENT_SOURCE_INITIAL.js"],
    files["helpers/VERIFY_BOUNDARY_SUBTREES.js"]
  ].join("\n");
  const api=(0,eval)(code+"\n({buildAudit,literalDeclaration,makeDefinitions,comparePublic,currentSource241Checks,verifyCompleteBoundarySubtrees,parseLean,expand,canonicalAst})");
  const hashes=(0,eval)(files["helpers/FINGERPRINT.js"]+"\n({fingerprint})");
  const generated=api.buildAudit(
    files["reference/SmallSevenLowerFour232Audit.lean.txt"],
    files["reference/SmallFourFiniteExit231Audit.lean.txt"],
    files["reference/FourMiddleSuccessor240Audit.lean.txt"]);
  if(generated.audit!==audit)throw Error("full literal regeneration differs");
  const defs=api.makeDefinitions([
    files["reference/Parent228.lean.txt"],
    files["reference/SmallSevenLowerFour232.lean.txt"],
    files["reference/SmallFourFiniteExit231Repair02.lean.txt"],
    files["reference/FourMiddleSuccessor240.lean.txt"],
    source]);
  const iface=api.comparePublic(source,audit,defs,api.literalDeclaration);
  const first=api.currentSource241Checks(source,audit,iface,
    {source:hashes.fingerprint(source),audit:hashes.fingerprint(audit)},
    {builder:files["helpers/BUILD_FULL_LITERAL_AUDIT.js"],verifier:files["helpers/VERIFY_LITERAL_INTERFACE.js"]});
  const boundary=api.verifyCompleteBoundarySubtrees(defs,iface,api);
  const removed="current literal retains full LowerMismatch expansion";
  if(first.rows.filter(x=>x.name===removed).length!==1)throw Error("observer preimage differs");
  const rows=first.rows.filter(x=>x.name!==removed).concat(boundary.map(({expected,...row})=>row));
  return {
    comparisons:rows.length,passed:rows.filter(x=>x.pass).length,
    failed:rows.filter(x=>!x.pass),rows,
    expanded_source_result:iface.expanded_source_result,
    literal_result:iface.literal_result,
    boundary_subtrees:boundary,
    source:hashes.fingerprint(source),audit:hashes.fingerprint(audit),
    native:false,independent_peer:false
  };
}

/*
Pure JavaScript DATA reproduction only. Never invoke Lean, Python, a native
runner, provider stage, or author/historical suite. The caller supplies an
in-memory map of the exact complete pinned texts listed by INPUT_BINDINGS.
*/
function reproduceCurrent249Review(files, fingerprint) {
  const U = new Function(files["tools/TYPE_UTILITIES.js"] +
    ";return {decls,telescope,compact,leanTypeAST,eraseScopedLiteralLets};")();
  const makeS = new Function(files["tools/STRICT_TYPE_UTILITIES.js"] +
    ";return makeStrictReview;")();
  const c = p => files["candidate/" + p];
  const contractsSaved = JSON.parse(files["CURRENT_COMPLETE_CONTRACTS.json"]);
  const ctx = {
    source: c("source/OneEightLow111FourBaseSevenLowerSixReentry.lean"),
    audit: c("source/OneEightLow111FourBaseSevenLowerSixReentryLiteralAudit.lean"),
    parent242: c("dependencies/FourLowerFiniteExit_CURRENT_REPAIR.lean.txt"),
    parent248: c("dependencies/FourBaseTwoExhaustiveReturn.lean.txt"),
    parent247: c("dependencies/FourBaseTwoMiddleReturn.lean.txt"),
    definitions: contractsSaved.definitions,
    phase: c("dependencies/ActualAncestorPhaseClosure.lean.txt"),
    acceptedReflected: c("dependencies/HeadTenTransientReflectedCarries.lean.txt")
  };
  const H = {fingerprint};
  const contracts = new Function(files["CURRENT_COMPLETE_CONTRACT_CHECK.js"]+
    ";return review249Contracts;")()(U,makeS,ctx,H);
  const structure = new Function(files["CURRENT_STRUCTURE_CHECK.js"]+
    ";return review249Structure;")()(U,ctx,H);
  const correction = JSON.parse(files["history/REVIEWER_TWO_SELECTOR_CORRECTION.json"]);
  const body = U.decls(ctx.source).find(x=>x.name==="existing_seven_eighteen_next").body;
  const compact = x=>x.replace(/\s+/g,"");
  const revised = new Map(correction.observations.map(x=>[x.name,
    compact(body).includes(compact(x.needle))]));
  structure.rows = structure.rows.map(x=>revised.has(x.name)?{...x,pass:revised.get(x.name)}:x);
  structure.passed = structure.rows.filter(x=>x.pass).length;
  structure.failed = structure.rows.filter(x=>!x.pass);
  const index = JSON.parse(c("COMPLETE_MEMBER_INDEX.json"));
  const custodyCtx = {
    ...ctx,index,carrier:JSON.parse(c("CURRENT_BODY_CARRIER.json")),
    descriptor:JSON.parse(c("PACKET_COMPLETE.json")),
    authorMain:JSON.parse(c("AUTHOR_REPORT.json")),
    bodies:Object.fromEntries(index.members.map(x=>[x.path,c(x.path)])),
    peer248:JSON.parse(c("dependencies/FourBaseTwoExhaustiveReturn_GENUINE_REVIEW.json")),
    peer242:JSON.parse(c("dependencies/FourLowerFiniteExit_CURRENT_REPAIR_GENUINE_REVIEW.json"))
  };
  const custody = new Function(files["CURRENT_CUSTODY_CHECK.js"]+
    ";return review249Custody;")()(U,custodyCtx,H);
  return {contracts,structure,custody,
    total:contracts.total+structure.total+custody.total,
    passed:contracts.passed+structure.passed+custody.passed,
    native_execution:0,author_or_historical_suites:0};
}

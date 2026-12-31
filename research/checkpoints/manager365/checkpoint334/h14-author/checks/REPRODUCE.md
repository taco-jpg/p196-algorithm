# Reproduce the H14/P9 one-cell source checks

Status: SOURCE_ONLY_UNCOMPILED. No Lean or numeric enumeration is performed.

Read checks/INPUT_MAP.json and recover every exact literal input by its pinned blob or original complete member. Verify the complete byte/SHA256/Git identities. Read checks/CHECK_HELPERS.json and checks/check_reversed_p_high.js.

const H = Function(helpers.H)();
const E = Function(helpers.E + ";return {apiDecl,publicExample,binderArgs,decl};")();
const R = Function(helpers.R + ";return {topBoundary,maskLeanPreservingLength};")();
const X = Function(helpers.X + ";return assertionBlocks;")();
const F = Function(helpers.F + ";return {rightSpineFields,proofTupleNames};")();
const check = Function(checker + ";return checkReversedPHigh;")();
const report = check(H,E,R,X,F,inputs,manifest);

Compare JSON.stringify(report,null,2) plus one terminal newline byte-exactly to checks/CHECK_REPORT.json. Selected result:1625/1625. The complete carrier includes all new source/API/audit/inverse evidence; the previous343 full assertions and requests are recovered literally through the full-audit inverse.

The original1624/1625 observer result and exact one-span comparison correction remain immutable. The initial comparison omitted the full proof body's leading by token; no source/audit/API/inverse changed. Its full original report and checker are pinned as external historical records rather than embedded again.

All four successor modes remain in the source. Neither continued mode is excluded. Source comparisons and full audit requests do not supply parsing, compilation, official replay or native admission.

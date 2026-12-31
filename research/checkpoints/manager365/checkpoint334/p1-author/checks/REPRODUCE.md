# Reproduce the exact P1/0 DATA checks

Status: SOURCE_ONLY_UNCOMPILED. This procedure performs pure JavaScript identity, text, API and inverse comparisons only.

1. Read checks/INPUT_MAP.json. Obtain each exact input through its immutable Git blob or original carrier route. Verify byte count, SHA256 and Git blob identity against the map.
2. Read checks/CHECK_HELPERS.json and checks/check_reversed_p_nine.js.
3. Construct the saved pure helpers:

const H = Function(helpers.H)();
const E = Function(helpers.E + ";return {apiDecl,publicExample,binderArgs,decl};")();
const R = Function(helpers.R + ";return {topBoundary,maskLeanPreservingLength};")();
const X = Function(helpers.X + ";return assertionBlocks;")();
const F = Function(helpers.F + ";return {rightSpineFields,proofTupleNames};")();
const check = Function(checker + ";return checkReversedPNine;")();
const report = check(H,E,R,X,F,inputs,manifest);

4. Compare JSON.stringify(report,null,2) plus one terminal newline byte-exactly with checks/CHECK_REPORT.json. The selected report is1714/1714.
5. Recover the entire unchanged H4 parent full audit using EXACT_INVERSE.json's full_audit prefix/suffix. Recover the first d290 source using its exact additive source inverse. The complete carrier embeds all new substantive records; older owner sources remain immutable exact external inputs, with complete used declarations in FULL_API.json.
6. The historical initial checker/report1713/1714 and the exact one-span observer correction remain under history/. That mismatch compared a Git-blob string to an identity object. Source, audits, API and source inverse were unchanged. The earlier API metadata inspection exception is retained in HISTORY.json.

No Lean parser, compile, kernel replay, host process, provider proof, numeric enumeration, branch mutation or native admission is performed or implied.

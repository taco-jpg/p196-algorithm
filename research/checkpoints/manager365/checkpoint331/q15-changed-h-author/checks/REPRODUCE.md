# Reproduce the saved DATA checks

Read every input in checks/INPUTS.json by its exact Git blob and verify the byte identity. This complete carrier embeds all new selected records; older immutable owners are exact external inputs.

Read checks/CHECK_HELPERS.json and the saved checks/check_q15_composition.js. Construct only the pure JavaScript helpers:

const H=Function(helpers.H)();
const E=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")();
const R=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")();
const X=Function(helpers.X+";return assertionBlocks;")();
const F=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
const check=Function(checker+";return checkFifteenReversedHComposition;")();
const report=check(H,E,R,X,F,inputs,manifest);

Compare JSON.stringify(report,null,2) plus one terminal newline byte-for-byte with checks/REPORT.json. The expected first completed report is1308/1308. history/AUTHOR_OBSERVATIONS.json preserves interrupted pre-dispatch assembly status; the first completed saved checker passed.

This is text extraction, not Lean parsing. No compilation, kernel replay, provider proof, finite enumeration, host process or Git ref action is authorized or claimed by this procedure.

# Reproduce the saved DATA checks

Read every input in checks/INPUTS.json by its exact Git blob and verify the byte identity. This complete carrier embeds all new selected records; older immutable owners are exact external inputs.

Read checks/CHECK_HELPERS.json and the saved checks/check_h6_exit.js. Construct only the pure JavaScript helpers:

const H=Function(helpers.H)();
const E=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")();
const R=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")();
const X=Function(helpers.X+";return assertionBlocks;")();
const F=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
const check=Function(checker+";return checkReversedHSixExit;")();
const report=check(H,E,R,X,F,inputs,manifest);

Compare JSON.stringify(report,null,2) plus one terminal newline byte-for-byte with checks/REPORT.json. The corrected selected report is1313/1313. The original completed report is1312/1313 and remains in history/FIRST_REPORT_1312_OF_1313.json. history/AUTHOR_OBSERVATIONS.json preserves the header-versus-proof-body checker correction and original checker/report identities; Lean source and audits are unchanged.

This is text extraction, not Lean parsing. No compilation, kernel replay, provider proof, finite enumeration, host process or Git ref action is authorized or claimed by this procedure.

# Reproduce the H4 DATA checks

The source is uncompiled. This procedure performs pure JavaScript text, identity, API, and exact-inverse comparisons only.

1. Read checks/INPUT_MAP.json. Obtain each exact input by its recorded Git blob or original immutable member route. Verify all byte/SHA256/Git identities before using the body.
2. Read checks/CHECK_HELPERS.json and checks/check_reversed_h_four.js.
3. Construct the pure helpers and execute the saved checker:

const H = Function(helpers.H)();
const E = Function(helpers.E + ";return {apiDecl,publicExample,binderArgs,decl};")();
const R = Function(helpers.R + ";return {topBoundary,maskLeanPreservingLength};")();
const X = Function(helpers.X + ";return assertionBlocks;")();
const F = Function(helpers.F + ";return {rightSpineFields,proofTupleNames};")();
const check = Function(checker + ";return checkReversedHFour;")();
const report = check(H, E, R, X, F, inputs, manifest);

4. Compare JSON.stringify(report, null, 2) plus one terminal newline byte-for-byte with checks/CHECK_REPORT.json. The first completed report is1594/1594 and its exact saved-body reexecution is also1594/1594.
5. The complete carrier embeds the new source/audits/API/inverse/supply/argument/check records. Earlier full owner sources remain immutable external inputs, with complete used declarations preserved in FULL_API.json. PARENT_FULL is recovered exactly by the full-audit inverse as well.

HISTORY.json preserves the pre-publication body-count observation: an initial rfl-only counting rule returned185; inclusion of the inherited complete SameIncomingDigits constructor/destructor assertion gives186. No candidate bytes changed. It also records the mathematical corrections to the tentative H4 path and interrupted pre-dispatch calls.

No Lean parse, compile, kernel replay, provider proof, numeric enumeration, host process, branch mutation or native authority is provided by these checks.

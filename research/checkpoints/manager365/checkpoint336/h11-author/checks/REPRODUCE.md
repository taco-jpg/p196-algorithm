# Reproduce the H11 rejoin source/data checks

No Lean, native, host or numerical enumeration is performed by this procedure.

Fetch all30 full UTF-8 inputs in checks/INPUT_MAP.json from their exact immutable blobs or original complete members. Verify the listed byte/SHA256/Git identities. Fetch unchanged CHECK_HELPERS.json at1ec2fae739b73decb109f9881a90dce657ecb645.

Instantiate H/E/R/X/F from the saved helper bodies exactly as in the inherited source-check workflow:
H=Function(helper.H)();
E=Function(helper.E+";return {apiDecl,publicExample,binderArgs,decl};")();
R=Function(helper.R+";return {topBoundary,maskLeanPreservingLength};")();
X=Function(helper.X+";return assertionBlocks;")();
F=Function(helper.F+";return {rightSpineFields,proofTupleNames};")().

Evaluate checks/check_h11_rejoin.js and call checkH11Rejoin(H,E,R,X,F,I,M), with whole literal input bodies I and the exact input map M. JSON.stringify(result,null,2)+"\n" must match CHECK_REPORT.json byte-for-byte:1799/1799, no failed comparisons.

The checker compares all346 inherited full assertion/axiom contracts,6 new complete types/applications and3 whole predicate bodies,17 private declarations,9 literal donor copies, the exact packed-five adaptation/inverse, every used public/primitive owner span, and the additive source/full-audit inverse. It verifies the literal22 inputs, all first/second lows, retained low Q9 alias, the nonlow Q9 following-cell room order and contradictory actual bounds, the exact full c3ed predicate match, and one same-j inherited transport call. The parsed inventory is352/3186/198, including the inherited full SameIncomingDigits constructor/destructor body check.

The closed parent source peer is checked through its exact whole-read decision and receipt bindings, without repeating that review or claiming native acceptance. The40 mathematical/source/scope topics are author inspection. No result here substitutes for Lean parsing, elaboration or kernel verification.

# Static reproduction

Load AUTHOR_INPUTS.json. Evaluate lean_declaration_parser.js 和 check_source_factory.js as function expressions; call checkSource(input, declarationParser). Expected result:14 PASS,0 FAIL. These are the same fourteen checks executed before publication. pin_factory.js returns the exact UTF-8/SHA/Git pin helper used for publication readbacks. No Lean, scalar census, accepted-proof replay, original endpoint, binary read, or validator is part of this reproduction.

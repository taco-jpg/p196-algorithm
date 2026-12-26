# Reproduction

Load `AUTHOR_INPUTS.json` and evaluate `check_repair_factory.js` as a function. Pass the existing `lean_declaration_parser.js` and the `pin` function from `pin_factory.js` in the parent checkpoint directory. Those two files remain exactly as published at cfa795020350db43531f89aeae53f122886de759. The function returns the 11 recorded text/API checks. It does not execute Lean or enumerate scalar assignments.

# Reproduction

The complete input files are in this packet. `build_source.mjs` exports `build(CONSTRUCTION)` and returns the exact Lean source and audit. `verify_source.mjs` exports `verify(files)` and checks the complete file map with embedded pure-JavaScript SHA-256/Git-blob functions. Both were executed in the Functions JavaScript runtime; no host, Lean, checker or provider code was executed.

The expanded predicate renderer is `expand_predicates.mjs`. The source and both audit renderers are required to reproduce exactly. Author checks are static checks, not a substitute for independent source review or native admission.

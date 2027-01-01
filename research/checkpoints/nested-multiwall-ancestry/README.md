# Mature nested multiwall relay

This is an exact finite decimal reverse-and-add relay, **not** a Lychrel existence proof.

- `NestedOlderMultiwallBirth.lean`: 13 original `CompleteStep` theorems for arbitrary independent nonnegative block multiplicities, and 14 strict-high/non-exceptional row witnesses. The seven cuts have block lengths 2, 6, 2, 2, 2, 6, 1. The clocks are GFFF GFFF GFFF G.
- The 1037-digit base witness and all seven individual one-block expansions were independently checked by exact integer reverse-and-add. The base witness has 14 nonpalindromic rows and length grows from 1037 to 1041.
- The final family is a nested outer 9/18/0 reservoir followed by the embedded inner phase-5 9/18/9/0 timer.
- The original fixed-prefix nine-clock relay has no earlier growth return; this alternate source supplies one genuine earlier GFFF macro. The extracted earliest prefix is itself prior-growth-rootless. Recursive bounded-root ancestry and true indefinite resource renewal remain open.

Independent root verification: exact Lean source blob `c79720e6118e44dbbdd94660db2cea4372a0da1c`; Lean 4.19 strict and official kernel checker passed all 27 exported endpoints with standard axioms only. Imports previously verified `BlockCutMacro` (blob `dfe51eeeda3b740fa8cd20ede5d5c136aa4df758`). Numeric/port witness packet blob `528866cc17cb11b53066251b5077a23bfeeaa378`.

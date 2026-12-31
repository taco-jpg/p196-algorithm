# Exact growth quotient return certificate checker

This source-only Lean 4.19.0 checkpoint reduces the original literal-196 safety problem to a finite certificate on the exact growth-reciprocal quotient language. The entry is the genuine age-20 growth checkpoint, K = 40983838904, width 11. Every consecutive growth return is represented with original carry semantics, both parities, return distances 1–5, genuine terminal centers and intermediate palindrome checks. The numerical/physical correspondence is exact in both directions, including the four-state shadow domain.

`GrowthReturnCertificate.lychrel_of_certificate` proves literal 196 safety when a concrete reader and finite closure certificate satisfy the original exact `checkAll` and entry acceptance tests. **No passing reader/certificate is supplied**, and this is not a completed Lychrel or universal-DFA impossibility proof. `GrowthReturnCandidateObstruction` records a genuine off-orbit counterexample to the simplest current-safe/unit/width candidate.

The archive contains 72 Lean source modules, exact dependency/hash manifest and verification script, and independent strict Lean + official kernel replay log (72/72 PASS). No `.olean`s or unrelated outputs. Only standard allowed axioms are reported. SHA-256 `7fe81103afd387a75a2400d588595993e084d850b9df2683c224b28f4099bec3` (213,966 bytes).

Extract into a clean directory; with Lean 4.19.0 and official lean4checker, run `python3 verify.py --checker /path/to/lean4checker --lean lean --jobs 2`. Main entry points are `source/GrowthReturnCertificate.lean`, `source/GrowthReturnChecker.lean`, and `source/GrowthReturnNumericComplete.lean`.

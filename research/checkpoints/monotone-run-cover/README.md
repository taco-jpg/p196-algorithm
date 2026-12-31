# Monotone run-cover: exact physical pumping and existential certificate

3 new modules, 10 original-source dependency closure. All three endpoints passed independent Lean 4.19.0 strict compilation and official kernel replay.

- `RunCoverPhysical.middle_loop`, `loop_insert`: a genuine middle self-loop in a three-letter constant run can be stretched preserving the full physical ports.
- `RunCoverStretch.expanded_complete`: simultaneous insertion at actual self-loop cuts preserves the original CompleteStep; `expanded_split` and `expanded_const` allow merged output runs to accumulate edits.
- `RunCoverCertificate.macro_exists`: a fully verified parameterized macro with true return and ordinary high/nonexception safety produces DecimalLychrelExistence.

This is a proof-ready route to a finite seed by width-expanding coverability, independent of a fixed-rank recurrence. The genuine finite seed and universally safe repeatable macro are still missing; these are conditional components, not a proof of existence.

Extract the base archives in manifest order, then this delta; verify source SHA-256, compile the manifest order in Lean4.19 with warnings-as-errors and replay each endpoint with official lean4checker. Only propext, Classical.choice, Quot.sound where required. Delta SHA256 7ce56a952e6bda68780d1257f4ce26b2e4a8632d3ffa8f965ad8833f7f5fe8a3.

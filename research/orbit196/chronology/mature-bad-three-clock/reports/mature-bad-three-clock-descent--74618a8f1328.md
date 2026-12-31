# Mature unsafe-row descent in three clocks

**Verified conditional theorem, not a proof of Lychrel status.**

For every uniform bound K on the number of strict-low ordinary folded coefficients of the literal 196 orbit, an actual unsafe row at age t ≥ 2 with sufficiently large halfwidth (explicit threshold in source) forces a strict decrease in that count within 1–3 true reverse-and-add steps. Such a row cannot be a three-clock local minimum. A global selection argument and the unbounded-count branch remain unresolved.

- Theorem: `Fusion196.MatureBadThreeDescent.mature_bad_descent_three`, source blob `13a6b27e668c9555e18a6d64ccfbbcaef6759a0a`.
- [Source-only Lean 4.19 replay package](mature-bad-three-clock-lean419.tar.gz), 186,546 bytes. SHA-256: `a39bf8e734ebec225c2d51b3cf76819278bc3233b844d2f562470b78d4a33a4f`.
- Independent clean replay: 58/58 modules, warnings as errors, official kernel checker; target axiom audit only propext, Classical.choice, Quot.sound. Source, exact dependency order, SHA-256 manifest, replay log, and verification script are included. No precompiled artifacts.

Extract and run `python3 verify.py --checker /path/to/lean4checker` with Lean 4.19.0. The original repository's arithmetic is unchanged. No passing DFA or universal DFA impossibility is claimed.

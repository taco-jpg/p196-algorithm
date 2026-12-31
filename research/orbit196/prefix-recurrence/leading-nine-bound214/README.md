# Uniform leading-nine recurrence: 214 clocks

**Verified 2026-12-31.** The original Lean 4.19.0 theorem `Fusion196.NoNineRankConcrete.marker214` states that for every admissible folded row of width at least 20, some genuine reverse-and-add iterate at time \(t\le 214\) has coefficient 9 among its first ten folded pairs. It tightens the previously verified bound of 323.

This is a recurrence property, not a proof that 196 is Lychrel or that no finite DFA certificate exists. An invariant excluding unsafe returns is still needed.

## Reproducible source bundle

[uniform-marker-recurrence-214-lean419.tar.gz](uniform-marker-recurrence-214-lean419.tar.gz) contains the 319-module transitive source closure, exact topological proof order and SHA digests, a portable replay script, and separate verification receipts. Only source and receipts are included; no compiled objects or duplicated working directories. Extract, install Lean 4.19.0 and a compatible official lean4checker, and run `python3 verify.py --checker /path/to/lean4checker` in the extracted directory. The bundle is packaged from the independently replayed source tree; the portable extraction script itself has not been rerun end-to-end.

- Final theorem source Git blob: `443192e9b77c3af92db822c041c0e5f16fa493e7`.
- Bundle SHA-256: `bcd6a9a1269f326362fdcc97bba9fd4fef493466eb78d92e50022a24b68de33b`.
- Original stages 1 and 2, fast stages 3–10, and final assembly passed strict compilation and official kernel checking. The fast replay finished 296/296 stages.
- The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

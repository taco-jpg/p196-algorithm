# Bounded-low chronology and moving-pulse analysis

**Verified 2026-12-31, Lean 4.19.0.** This is a conditional analysis of the original folded reverse-and-add dynamics, not a proof that 196 is Lychrel and not a finite DFA certificate.

## Main results

- `P196.ChronologicalCenterAccounting.first_extinction_signed`: exact growth/attack budget at the first extinction of a positive centered reserve.
- `P196.ChronologicalFullLowGap.fullLow_gap_budget`: if a full-low row has at most K strict-low ordinary pairs and a later full-low row occurs after H clocks following the next row, its half-width is bounded by K + (K+1)(H + flatCount).
- `Fusion196.SparsePulseMassDescent.minimum_mass_normal`: bounded non-nine mass, retreating defects and a paired backward model give a positive minimum resource and normal window.
- `Fusion196.SparsePulseNormalizedReturn.actual_normalized_return`: under exact backward approximation and the normal resource hypothesis, arbitrarily late literal samples reproduce the same finite pulse state.
- `Fusion196.ActualPulsePaddedArc.actual_padded_arc`: true opposite-nine margins produce an exact physical arc between padded pulse segments.

The remaining mathematical task is to eliminate or solve the genuinely recurrent cases under the required hypotheses and connect them to unconditional literal safety. None of these conditional results settles the unbounded-low branch or the all-N DFA obstruction.

## Reproduce

[Source-only Lean 4.19 bundle](bounded-low-chronology-lean419.tar.gz) contains 161 source modules, a manifest of exact SHA-256 source hashes and topological proof order, a replay script, and the independent clean strict compilation/kernel replay log. Extract it into an isolated directory and run `python3 verify.py --checker /path/to/lean4checker` using Lean 4.19.0. All 161 source hashes match the manifest; 161/161 clean strict compile and official kernel checks passed. No compiled objects are included. The portable extraction script has not been rerun separately.

Bundle SHA-256: `a9f4526ff50d0f70ce32b0abbe77fa79447e3efff4f0235c718ba4dce9d14228`.

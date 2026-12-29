# REPORT_208 section4.2: exact cyclic minima

## Source and definitions

The source is [REPORT_208](certificates/return-guards/satisfiability-and-thresholds-paper.md), section4.2. For a signed gain function `a` and positive period `P`, `rotated a P i k = a ((i+k)%P)`. The function `leastAt` is the already verified `Agent205.CyclicGuards.reserve`, applied to this rotated gain sequence, the constant floor2, and prefixes of lengths0 throughP-1. It is exactly the paper's `2 + max (-S_i(k))`; the existing reserve theorem supplies its maximum characterization. No separate sum or maximum semantics replace that source theorem.

## Minimality and feasibility

`rotated_total` proves that the sum of one full cycle is independent of its starting phase. `shift_sum` relates a prefix at the next phase to a one-longer prefix at the current phase. This handles the final wraparound case in `leastAt_cyclic` using the nonnegative total. Thus the least reserves themselves form a feasible cyclic vector, rather than merely a translated prefix potential.

`cyclic_prefix_bound` iterates every competing feasible bound through any number of edges. The floor at the reached phase then forces each original bound to dominate every prefix deficit. `leastAt_minimal` and `least_cyclic_bounds` express exact componentwise minimality, with no uniqueness or equal-total hypothesis imposed on the competitor.

## Ceiling, sharpness, and negative drift

A local lower gain bound of minus2 implies every length-k prefix is at least minus2k. Since the reserve examines only k<P, `leastAt_ceiling` proves the ceiling2P. The empty prefix proves the lower floor2. This ceiling does not require nonnegative total by itself; that condition is required for cyclic feasibility.

For every P>=1, the literal `extremal` gain sequence has P-1 entries equal to minus2 and a last entry equal to2(P-1). Its total is0, its least bounds are feasible, and the first one equals2P. This proves sharpness only for abstract integer gain data; no return-certificate realization is inferred.

`actual_segment` and `actual_cycle_drift` derive `x(nP)=x(0)+nD` from the actual per-step recurrence, including modular phase indexing. `negative_drift_exits` supplies a finite lap violating the floor2 when D<0. `no_correlated_infinite_domain` quantifies an arbitrary relation on the two counters and an arbitrary second-counter path: correlations cannot prevent that violation.

## Adapter to the unchanged return checker

`Certificate.lean` imports `CertificateBounds208.BoundSynthesis`, which retains the original `Agent109.Cert.check`. The new `outerBounds` and `innerBounds` are the exact least reserves converted to natural numbers. `leastNat_cast` proves the conversion preserves their values.

`original_gain_floors` derives the minus2 local bound from the actual definitions `dg=gamma+j+j1-2` and `dh=gamma+j2+k-2`; it is not an additional input assumption. `minimal_bounds_valid` fills exactly the original checker clauses, reusing the original safety proof and all supplied structural word equations. The existing `withBounds` retains the states and all trimming counts.

`minimal_checker_iff` proves exact acceptance iff the original structural cycle is valid and both total gains are nonnegative. `original_checker_minimal` compares against any other bound functions accepted by the same checker. `original_bounded_synthesis` combines actual checker acceptance, both2P ceilings, and componentwise domination of every competing accepted choice.

## Scope and verification

Four Lean4.19.0/Std modules expose19 registered endpoints, all listed for axiom inspection in `Main.lean`. No custom axioms, admitted proofs, native evaluation, finite period caps, or new checker semantics are used. The package completes the two universal theorems in source section4.2; it supplies no structural return cycle or decimal Lychrel witness. Existing feasibility and certificate soundness results are imported, not duplicated as new claims.

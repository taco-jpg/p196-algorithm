# Independent static source review: GrowingPredecessorFourth

Verdict: PASS_STATIC_CONTRACT. No mathematical or source-interface blocker found. This is a source-level review; no Lean compiler/checker execution or proof acceptance is claimed.

Reviewed module: `P196.Prefix10176.GrowingPredecessorFourth`.

| Input | Bytes | SHA256 |
|---|---:|---|
| GrowingPredecessorFourth.lean.txt | 4291 | 0ed32f21ff93ecd4d78b5976ca456aa7bd2b263d9b8e7f5a38b9a42c7704a726 |
| GrowingPredecessorFourth.expected-audit.lean.txt | 2084 | 52ddb7c8054cf290436a3fe2fd07a6a92d74947189e6b31161df156d6c7b26b1 |

The sole direct import is accepted `P196.Prefix10171.Branch1279.PhysicalTransport`. Its exact source was reread at accepted commit `be4538a97c3f6c8ca51a2291cb11fd89a09bb4ca`, blob `fa2367d6e8d02d4acb5a703be2ccc028b67414ec`. No dependency proof was repeated.

## physical_growth_fourth_cases

The10 named binders retain one actual B→C edge of widths L→L+1, B admissibility, L≥4, terminal carry1, B prefix(12,7,9), C prefix(3,10,16), 和 C3≥16. The prefix gives low carries B2=B3=0. The growth emission at output2 yields `16=9+(7+carry B(L-2))%10`, hence the high cut at L-2 is0.

The fourth growth emission is `C3=B3%10+(9+carry B(L-3))%10`. C3≥16 forces the second inlet0, since inlet1 would make the second remainder0 和 leave a sum≤9. The reflected transition then gives `0=(B3+carry B(L-4))/10`. Thus B3≤9, C3=B3+9, 和 B3∈{7,8,9}; B3=9 forces the inward cut at L-4 to0. Every displayed cut is the original B carry function. All argument orders match the accepted transport interface.

## physical_nongrowth_growth_fourth_cases

The14 named binders add a genuine A→B nongrowth edge at the same L, A admissibility, A prefix(6,3,9), 和 terminal carry0. B admissibility is derived from that edge before applying the first theorem. The A low carries at2 和3 are0. The actual B2=9 emission forces `carry A(L-3)=1`.

With x=A3 和 a=carry A(L-4), the two actual equations are `1=(x+a)/10` 和 `B3=x%10+(x+a)%10`, with x≤18 和 a≤1. Combined with the first theorem's B3∈{7,8,9}, the result is exactly

| A3 | B3 | C3 | carry A(L-4) |
|---:|---:|---:|---:|
| 13 | 7 | 16 | 1 |
| 14 | 8 | 17 | 0 |
| 9 | 9 | 18 | 1 |
| 14 | 9 | 18 | 1 |

No sufficient-realization claim is introduced. Every row remains the same A, B, C throughout both physical edges.

## Width overlap, types 和 acceptance boundary

The premise L≥4 suffices for every queried physical fourth index. The rewrites `L-1-1=L-2`, `L-1-2=L-3`, 和 `L-1-3=L-4` keep natural-number subtraction; no proof assumes disjoint ends. At L=4 or5 the actual cuts can overlap the low cuts, 和 B's prefix is in fact incompatible with admissibility at those widths (the accepted transport module already contains that width result). The present theorems do not need to reprove or assume a larger width.

Both audit examples reproduce the full original hypotheses 和 conclusions, applying all10 or14 named binders to the corresponding fully qualified theorem. There is no silently unused external binder in the expected-type applications. Both axiom commands refer to the matching public endpoints. Source options disable implicit variables 和 asynchronous elaboration; no new axioms, proof holes, native decisions, arbitrary independent inverse witnesses, or external automation occur.

Residual obligation: the coordinated strict compile, same-object replay, 和 imported expected-type/axiom audit must accept these exact source bytes. This review provides no substitute for that native gate.

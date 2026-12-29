# Independent statement review: three supplied orbit rows

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/eroding_run`. This role attribution binds the source identity below; it is not a cryptographic signature.

**Verdict: accepted.** The composition retains the identical supplied R, Q, and P throughout both checked transitions. No specification problem was found. The reviewer executed zero compiler, provider, checker, inverse-search, or rank-computation runs.

Reviewed source: `P5GrowingThreeRowChain.lean`, 3354 bytes, SHA256 `8ab4d72ac1f102db62ffae04ec39a9159034c10b0e7c81da3652b8a1b9373508`, Git blob `43fc9f93906e26255287cde9bbf177f0b0a384ce`.

Namespace: `P196.Direct196Nongrowth.P5GrowingThreeRowChain`. Reviewed definitions/endpoints: `QTarget`, `growing_profile_q_target`, and `canonical_growing_p_five_three_row_chain`.

## Identical intermediate row and complete case coverage

`growing_profile_q_target` derives the exact three Q alternatives from all four growing-P profile cases. The tail13 source alternatives and tail14 source alternative are all handled. `TailCase` is the predicate from the checked Q-parent module; no narrower substitute is introduced.

The numeric composition applies the existing P-growing width/profile theorem to the supplied Q and P. It then applies the existing Q-parent theorem to the supplied R and the identical Q. Its R profile remains indexed by the actual coefficients `columnSum q N 3` and `columnSum q N 4`; it cannot select an unrelated Q tail. Although `QTarget` extracts only the coefficients needed by the second theorem, the complete original Q carry profile remains in the final conclusion.

Q→P growth remains the explicit hypothesis `carry (columnSum q N) N=1`. R→Q nongrowth is a conclusion of the checked Q-parent classifier, whose proof covers both possible incoming modes. The composition does not silently assume R→Q nongrowth or an age-to-growth theorem.

## Ages, widths, and both maps

The three supplied canonical representations are exactly R at `orbit n (t-2)`, Q at `orbit n (t-1)`, and P at `orbit n t`. The hypothesis `2≤t` supplies both endpoint age guards. The equality `t-1-1=t-2` transports the existing R representation into the Q-parent theorem without replacing it. In particular, `t=2` remains allowed and places R at age0; the theorem does not silently treat R as a positive-age row.

The conclusion retains `M=N`, `N+1=L`, `L≥10`, `N≥9`, the tail14 bounds `L≥12,N≥11`, and the stronger `q4=9` bounds `L≥11,N≥10`. Both exact `nextWidth` equalities remain present.

Both complete actual column maps are retained:

```lean
∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i
∀ i, i<N → nextColumns (columnSum r M) M i=columnSum q N i
```

The first map uses the supplied P widthL; the second uses the supplied Q widthN. The conclusions retain both `GrowingProfile (columnSum q N) N z` and `NongrowingProfile (columnSum r M) M (columnSum q N 3) (columnSum q N 4)`. No equality of irrelevant infinite tails or independent replacement fringe is required.

## Existing verification evidence

Existing author receipts were read directly. Compile, same-object replay, and imported expanded audit each report exit0, with elapsed1.2929754030046752s,1.3578071619995171s, and 0.6185126009950181s respectively. Their source identity matches this review. The object SHA256 is `2a601ed962fcd8c48233f73d486346f6e62da8ea9f1d3d388f06da958d8a3684`. Replay and audit record unchanged object identity; all stages record six unchanged providers.

The source axiom log reports zero axioms for `QTarget` and `growing_profile_q_target`; the numeric composition uses only `propext`, `Classical.choice`, and `Quot.sound`. This review did not repeat any Lean execution.

## Scope

This is a conditional three-row composition, with actual Q→P growth explicit. It does not itself establish terminal exclusion, close an original branch, exclude the allowed early ages, or decide P196. Any longer backward chain must retain its own adjacent-age guards before applying a theorem that excludes a prefix only after two steps.

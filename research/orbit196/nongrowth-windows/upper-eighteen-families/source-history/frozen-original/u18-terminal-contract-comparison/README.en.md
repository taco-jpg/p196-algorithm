# Exact U18 / terminal100 contract comparison

**Result:** the reviewed accepted terminal100 and all-clock conclusions do not eliminate the complete family
`U_n = ([11,7,18,12,4] ++ replicate (n+7) 6, none)`.
They also do not provide its membership in the literal196 orbit. The required SAME canonical orbit equalities remain absent.

This is a source-contract review of existing Lean results. It introduces no theorem, compiler invocation, checker invocation, provider modification, runtime or branch/ref update. The complete machine-readable record is `CONTRACT_COMPARISON.json`.

## The SAME physical rows

The accepted family proofs use one original numeric orbit. The entries below are folded pair halves with the indicated center; they determine the entire symmetric active coefficient rows. Let `L=24+2*n`, `W=L+1`, `Z=W+1`.

| Row | Family time | Terminal time | Pair half | Center | Width | Outer carry |
| --- | ---: | --- | --- | --- | --- | ---: |
| U | 8 | T−6 | [11,7,18,12,4] ++ 6^(n+7) | none | L | 1 |
| V | 9 | T−5 | [2,9,16,12,7,10] ++ 12^(n+6) | 12 | W | 0 |
| R | 10 | T−4 | [5,9,13,5,16,1] ++ 6^(n+6) | 6 | W | 0 |
| G | 11 | T−3 | [11,9,6,12,12,3] ++ 12^(n+6) | 12 | W | 1 |
| E | 12 | T−2 | [2,1,16,9] ++ 6^(n+9) | none | Z | 0 |
| Q | 13 | T−1 | [4,3,12,9,13] ++ 12^(n+8) | none | Z | 0 |
| D | 14 | T | [8,7,5,0,8] ++ 6^(n+8) | none | Z | 0 |

The `U18WidthFamily599.all_stages` theorem proves the SAME orbit representations through time14. `unbounded_width_controls` includes eight genuine incoming generations before U, nonpalindromicity at every own time below15, and a palindrome at15. The explicit seed join is published at [291abcb4](https://github.com/taco-jpg/p196-algorithm/tree/291abcb4ca12bc22956eef77ef1585ef75841515/research/checkpoints/manager599-explicit-u18-family-phase-join). Its source is `66eb0cd96c5e46e5bee4b0adb28717bdb8d60c27`; original compile, same-object replay and full five-endpoint imported audit all passed. No gate was repeated for this comparison.

## What the complete accepted terminal contract actually requires

The latest endpoint is
`P196.Direct196Nongrowth.EarlierHistoryRefinement.actual196_later_nongrowth_supplies_all_clock_terminal_cuts`,
source [8c70de7b at c77a531b](https://github.com/taco-jpg/p196-algorithm/blob/c77a531bb7c732bfb85b4cef212ac90fb7122447/research/checkpoints/manager529-all-clock-terminal/P196/Direct196Nongrowth/OriginalK3AllClockTerminalCuts.lean.in).

Its eleven explicit inputs include the SAME supplied digit rows:
`Canonical (orbit 196 (T-3)) g W` and `Canonical (orbit 196 T) d Z`.
It also requires G growth, D head at most9, and
`∀ s, T-3<s → s≤T → ∀ f K, Canonical (orbit 196 s) f K → carry (columnSum f K) K=0`.
The last interval includes **D itself**, as well as E and Q.

The existing family is genuinely physical and matches the local clock1001000. Every D coefficient is at most9; E second is1, so it also matches the explicit not-nine check. This does not instantiate the literal196 canonical inputs.

The endpoint preserves complete U→G and G→D maps, all six earlier clock arms, intermediate canonical rows, age pruning and conditional profiles. The additional001/010/101 profiles do not activate on this SAME earlier100 row. In the active100 arm, the third chain is `18→16→13→6`, compatible with the full third relations and bounds. The later generic cut forbids `G2∈{3,8,12,17}`; here G2=6. The other cut requires G0=10; here G0=11. The F5 consumer restricts only fourth0 or9, while U fourth is12.

## The actual clock cannot be assigned freely

At its own terminal time T=14, U has age8 and width24+2n. The accepted actual196 inequality `2*L ≤ (T-6)+7` would require `48+4*n≤15`, so this own-clock family cannot satisfy the actual196 endpoint. The original source-only `CommonFrame` also requires T≥110.

For a hypothetical occurrence of the SAME U at actual196 time k=T−6, the existing width bounds require
`41+4*n ≤ k ≤ 85+8*n`, equivalently `47+4*n ≤ T ≤ 91+8*n`.
Combined with T≥110, these displayed bounds exclude n=0,1,2. They do not eliminate the whole unbounded family.

The accepted residue-aligned subfamily n=2r has assigned seed age38+8r, U age46+8r and terminal time52+8r. These numerical width inequalities hold, and T≥110 holds for r≥8. Equality modulo99 still supplies neither actual canonical equality nor genuine pre-seed history nor the global first-hit premise. These interval calculations are source-level algebra, not new compiled declarations.

## The selected-seed coverage gap

The exact old `Original24GlobalInterface` source is blob
`4749801f652b40fedc027afc362357cec565e5c9`. It labels itself specification-only. Its selected input at local time T−6 requires SAME-row prefix
`[1,7,15,11,r]`, with5≤r≤8. The U family has prefix `[11,7,18,12,4]`.
Under literal actual canonical equality, the first coefficients already conflict. Thus selected Original24 proofs cannot eliminate this case without the unproved universal seed supplier or a complete residual-cover/complement theorem.

The old source-only `K3NotNine` additionally contains `OneNineClockProfiledRun T ell 3 W D E G`. Its complete definition was not recovered in the bounded inspection; request17201 asks the original holder370 for its exact body. The accepted mandatory envelope deliberately omits this named premise. **No assertion that the complete old K3 record holds for the family is made.**

## Exact remaining obligation

An explicit family-specific actual-orbit target would be
`∀ k n, ¬ Represents (orbit 196 k) (U18WidthFamily599.u18 n)`.
It is an unresolved proposed statement, not a theorem in this packet. The original universal selected-seed supplier remains a separate unresolved obligation.

Manager599 owns the distinct inverse analysis of the earliest F_n row. A no-predecessor theorem for F_n prevents extending that particular eight-generation history. It does not alone exclude every alternate history that reaches the same U_n; that requires universal inverse coverage. Its newly reported native success is not re-reviewed or used as source-bound evidence in this report.

P196 remains unresolved.

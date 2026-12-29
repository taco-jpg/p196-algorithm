# Q4 return reduction — source only

The candidate retains the complete original 26-argument Q4 conclusion 和 refines the SAME selected `finish`, `base`, 和 run interval. It adds no caller premise. The new source 和 full literal audit have not been compiled, replayed, or admitted.

Set `k = i + 2`, `n = finish + 1`, `T = nextColumns U L`, `R = nextColumns T L`, `Q = nextColumns R L`, `B = nextColumns Q L`, 和 `C = nextColumns B (L+1)`.

## Sharper return alternatives

The proposed refinement derives `finish + 2 < W`, `P n = base + 9`, incoming P carry after `n` equal to 1, reflected P carry at `W-n` equal to 1, incoming U/T/R carries at `n` equal to `100`, 和 incoming Q/B/C carries equal to `010`. Reflected Q carry at `L-n` is 1.

| Alternative | Exact endpoint | Future state |
|---|---|---|
| Immediate base 5 | `finish=k`, U/T/R/Q = `4/9/9/9` | `B n=14`, `C n=9+e`, where `e=carry B ((L+1)-(n+1))` remains its actual bit |
| Delayed base 5 | `k<finish`, U/T/R/Q = `4/9/9/9` | `B n=C n=9`, reflected B/C after `n` equal `01`; the exact six-field `FutureNineFrame.Frame Q L n` follows |
| Delayed base 9, Q14 | `k<finish`, U/T/R/Q = `8/18/17/14` | `B n=4`, `C n=9+e`; reflected U/T/R after `n` equal `110` |
| Delayed base 9, Q15 | `k<finish`, U/T/R/Q = `8/18/17/15` | `B n=5`, `C n=11+e`; reflected U/T/R after `n` equal `111` |

In both base-9 alternatives, incoming reflected B/C at `(L+1)-n` equal `01`. No unconditional value of the remaining bit `e` is asserted.

The original base-7 alternative is removed by the retained public `same_six_matched_seven_high111_impossible`. A base-9 endpoint with Q9 is removed by the retained public `same_matched_large_zero_low_two_high_zero_impossible`. These supplier proofs are reused; they are not claimed as new mathematics.

## Exact existing phase bridges

`same_q4_delayed_five_future_frame` exposes the delayed base-5 Q-only Frame at the SAME endpoint `finish+1`. It preserves the actual Q/B/C witnesses.

`same_q4_five_existing_return_step` derives the existing P-only `UpperFourLowZeroArrival P U W L (finish+2)` from either base-5 alternative. Its premises are all supplied by the original 26 inputs 和 the returned profile. This retains the complete existing U4 successor classification: the lower-mismatch U4 case or matched successors with bases 2, 3, or 4. If the actual successor Q is 9, the same theorem also derives the six-field Q future Frame at `finish+2`. The Q9 condition is a returned implication.

This bridge uses `Matched P`, not an inferred `Matched A`. No A witness is introduced.

## Concrete limits on further reentry

The retained `CanonicalNineFuture` 和 the canonical UpperLow100 finite-return API require incoming Q carry 1 和 incoming B carry 0. The new endpoint carries are Q0/B1. Those canonical hypotheses therefore cannot be substituted at this endpoint. Matching the U/T/R row does not remove that mismatch.

The immediate base-5 endpoint also has B14, so it does not satisfy the B9 premise of `FutureNineFrame`. The conditional next-Q9 bridge resolves this at the actual following index; it does not assert unconditional Q9 propagation.

The base-9 Q14/Q15 alternatives remain open. The result does not prove full corridor reentry, a global decreasing-index invariant, realizability, a branch contradiction, or P196.

## Proof organization 和 custody

The new proof selects the existing finite-return witness once. Seven retained private declarations are copied exactly apart from trailing separators: four row identities, the growing-row identity, the nonhead boundary lemma, 和 the existing bounded UpperLow100 row classifier. Their exact bodies 和 source hashes are recorded in `SOURCE_ASSEMBLY.json`.

A new conditional carry invariant transports reflected B=0 to reflected C=1 和 incoming C=0 along the SAME upper run. The initial ports come from the retained `same_nine_one_two_four_future_entry`. At delayed Q9 returns, the already checked `NormalSixteenSixRowsFutureCut.frame_future_cuts` supplies the remaining cuts. The immediate 和 delayed B-emission formulas stay distinct.

The source exports arities 26, 10, 和 26. The audit contains all three complete literal statements, three `#check` commands, 和 three axiom queries. The original 26-argument source telescope 和 literal telescope are byte-exact after reversing only the theorem-name change. The entire original literal conclusion is retained as the first conjunct.

Current DATA checks validate source custody, interfaces, exact reuse, 和 literal assembly only. They do not establish Lean elaboration or proof acceptance. No historical author suite, finite enumeration, compiler, checker, controller, or native stage ran for this candidate. Some imported source suppliers remain uncompiled; their qualifications are preserved in `SOURCE_SCOPE.json`.

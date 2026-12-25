# Actual196: trailing-zero gaps 和 the causal-history boundary

## Finding

The external trailing-zero result supplies a **conditional local gap between last-digit-zero events**. It does not supply palindrome avoidance, an invariant containing the actual seed196, or an entry into the cap/return certificates.

The distinction is visible in the author’s own example:

`1009 → 10010 → 11011`.

The middle number is an ordinary reverse-and-add image with exactly one trailing zero. Its successor `11011` is a palindrome. Thus even the stated image premise plus the promised zero-free interval can coexist with a palindrome at the first following step. This is a scope check on the proposed criterion; it does not rule out every seed-specific history invariant.

No Lean theorem, solver query, orbit experiment, proof execution, or new acceptance was produced for this investigation.

## Primary source 和 exact statement

The primary sources are [MathOverflow question519961](https://mathoverflow.net/questions/519961/reverse-and-add-forced-gaps-between-trailing-zeros-3-8-13-21-26-known) by Dimitar Petkov Dimitrov, plus the linked repository pinned to commit [36c671eb9ab10f7f3c66a96e26aa878b880f873e](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros/tree/36c671eb9ab10f7f3c66a96e26aa878b880f873e).

Write T(n)=n+rev10(n). The claimed theorem assumes a positive ordinary source m, n=T(m), exactly k≥1 terminal zeros in n, 和 decimal width(n)≥2k+2. It concludes T^j(n) mod10≠0 for every 1≤j≤S(k):

| k | 1 | 2 | 3 | 4 | ≥5 |
|---|---:|---:|---:|---:|---:|
| S(k) | 3 | 8 | 13 | 21 | 26 |

The [proof](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros/blob/36c671eb9ab10f7f3c66a96e26aa878b880f873e/PROOF.md) obtains the initial boundary shape from the source’s symmetric digit-pair sums: the first coefficient is10, the next k−1 are9, 和 the next differs from9. The consequence for the leading digits is the pair of prefixes described there.

The proof then tracks w=min(k,5)+1 digits at each end. With M=10^w, leading block p 和 trailing block q, the bottom block updates as (q+rev_w(p)) modM. The top block uses t=p+rev_w(q)+c, with c∈{0,1}; it is t if no overflow occurs, otherwise floor(t/10). The two ends are disjoint under the width premise. Since decimal width cannot decrease, every actual step is covered by this nondeterministic transition. For k≥6 the same six-digit starting superset covers the case k=5.

The [Python source](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros/blob/36c671eb9ab10f7f3c66a96e26aa878b880f873e/verify_Sk_v2.py) performs finite set propagation until a terminal zero becomes possible. Its table was **not recomputed here**. The [README](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros/blob/36c671eb9ab10f7f3c66a96e26aa878b880f873e/README.md) explicitly leaves formal verification 和 literature novelty unestablished; its sharpness evidence covers listed parameters rather than every k.

## What the mechanism remembers

The image condition n=T(m) is substantive: it couples the initial ends through one genuine predecessor. It is stronger than merely assuming that an arbitrary number ends in zeros.

After initialization, however, each abstract step permits either middle carry. A path in that finite boundary graph need not be realized by one shared interior evolving through all its rows. The coverage argument deliberately allows such extra paths. That is sound for proving a finite exclusion from the overapproximation, but it does not establish a causally complete model or a closed safe region for196.

The theorem also supplies a **lower bound on a waiting time**, not a uniform upper bound. It says neither that a later zero must occur nor that actual196 zero events continue with a bounded gap. No implication from a palindrome hit to a forbidden zero-event pattern is supplied.

## Comparison with immutable main12dc1755

The comparison used exact source bytes from commit [12dc1755e0a2c2ae3a585de7df88a44a18bb52bf](https://github.com/taco-jpg/p196-algorithm/tree/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf), the corresponding [results ledger](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/RESULTS.md), 和 the earlier source-bound audit f195df14ebbee24de468a5e39a765e2ef3622628. A complete Lean tree listing was inspected by filename; selected source bodies were read. This is not a full source-text search of every module.

| Existing result | Exact relevant scope | Consequence for this investigation |
|---|---|---|
| DecimalZeroGap.ZeroBound / zeroBound_next | Spatial intervals of zero pair coefficients, propagated under a mass premise through the actual overflow-dependent update. | This is a different zero-gap notion. Its name alone does not establish the external temporal table. |
| CarryWordTermination.every_positive_integer_has_fast_same_carry_representative | Every positive input admits a same-width, same-complete-current-carry representative reaching a palindrome within1..4 steps. | A globally closed safe predicate saturated by that current quotient cannot work. The representative is not promised a matching causal past. |
| DifferenceObservability.nine_carry_words_determine_pair_sums / nine_carry_words_determine_next_integer | Nine complete consecutive carry words, including terminal carry, at shared initial width. | This already strengthens the eleven-word theorem named in the earlier audit. It reconstructs pair sums 和 the next integer, not the original digit split. |
| Agent10NineCarrySharp.nine_is_exact_uniform_threshold | Nine is the exact uniform complete-carry observation threshold; eight fails at some width. | Another complete-carry reconstruction wrapper would duplicate existing work. |
| ClockedObservationObstruction | Safety is quantified over every integer matching an observation at a stated time. | The competing integer is not equipped with a matching causal predecessor chain. The theorem cannot be enlarged silently to forbid all past-history methods. |
| FiniteExteriorHistories.Obstruction | Fixed cutoff/time exterior histories retain phase 和 width ambiguity in their stated nonneutral model. | Those quantifiers do not identify an arbitrary actual196 history or prove palindrome safety. |

The first two results appear in [LychrelDigitSums.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Foundations/LychrelDigitSums.lean). The stronger reconstruction is explicit in [DifferenceObservability.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Agent10EightCarry/DifferenceObservability.lean) 和 [Agent10NineCarrySharp.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Agent10NineCarrySharp/Agent10NineCarrySharp.lean). The other scope boundaries are literal in [ClockedObservationObstruction.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Orbit196N228Separation/ClockedObservationObstruction.lean) 和 [FiniteExteriorHistories/Obstruction.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/FiniteExteriorHistories/Obstruction.lean).

Reinterpreting nine actual consecutive observations as a past window does not yield a bounded-state shortcut. At shared width at the start of that window, equality already fixes the next integer and hence its later deterministic successors. The observed words remain width-dependent objects; their lengths are unbounded. This observation is a logical use of the existing result, not a new theorem.

## A concrete causal-past question that remains separate

The current-carry saturation obstruction leaves room for a **matched inverse layer**, because its fast representative need not possess the required predecessor or the required earlier carry word. The comparison must preserve one actual intermediate number, not combine unrelated one-step witnesses.

There is a specific existing ordinary family on which to pose that question. Let F_r be the already defined residual-five fiber. The current list `predecessors r` contains exactly the positive ordinary v with T(v)∈F_r, across all source widths. Its counts, the source digit mass9r+7, 和 the carry count r are already available. Repeating those shapes or counts would add no new mechanism. See [PredecessorMass/Basic.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/ResidualFivePredecessorMass/Basic.lean) 和 [PredecessorDigitMass/Basic.lean](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/ResidualFivePredecessorDigitMass/Basic.lean).

The next concrete check would classify positive u such that **T(u) belongs to that exact existing list**, retaining v=T(u), its canonical digits, both actual carry words, 和 both actual widths. Equivalently the same chain satisfies u>0, v=T(u)>0, 和 T(v)∈F_r. This is a question about the next causal inverse layer of a specified ordinary fiber. It is not a claim that the layer is empty or that it excludes196.

The repository already contains [actual two-step incoming families](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Drafts/Agent3TwoHistory/TwoHistoryTheorem.lean), with exact full-word transitions 和 ordinary realization. Those families depend on a prescribed finite horizon; they do not provide an actual196 seed witness. They are a reason to reuse the existing inverse-path semantics 和 check ownership/novelty before any further construction.

A useful all-time consequence would still need a seed-specific obstruction: incompatibility with the actual196 predecessor chain at arbitrary time. Counts of locally allowed paths, another finite avoidance family, or a freely chosen middle-carry itinerary do not provide that implication. The actual-history/reverse-collector lane owns that next decision. No new wrapper, inverse enumeration, or conjectural Lean endpoint was started here.

## Preservation 和 limitations

The companion audit binds19 exact primary/source bodies, with full Git identities, SHA256 和 byte counts. In particular:

| File | Git blob | SHA256 | Bytes |
|---|---|---|---:|
| External PROOF.md | c594db2a7ac928fe89fce14fa0739aac19f66dbc | 9efae7d1dc90c042e84459dbe8362e3444673004042677f23b6098c72c177e70 | 4439 |
| External README.md | f93a9f71616c7a145025c4405ac232276790a546 | b211436c63e48ad05b9c4291eb2086d85f46a376b47e900f30451cdcf1195207 | 2859 |
| External verify_Sk_v2.py | b0d8364120ae20452de70b305ef5aa19b7ed3af6 | 085bbd0afa386afcb1ac6ee5c0ad3254433b6ed412ac5642e6fcfa858f4f970c | 4217 |
| Earlier actual-history audit | f195df14ebbee24de468a5e39a765e2ef3622628 | c7cfc1d563beb01e5be1c51d044b51177f355f030405d3cd5f6dd22384596bdc | 12671 |

The exact3/8/13/21/26 temporal endpoint was not found in the selected bodies or ledger search. That limited result is **not** a repository-wide absence proof or a literature novelty claim. The external numerical computation remains unverified by this lane. P196 remains unresolved.

# Independent statement review: predecessors of `[7,4,12]`

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/eroding_run`. This role attribution binds the source identity below; it is not a cryptographic signature.

**Verdict: accepted.** Growing and nongrowing modes are both covered, the same supplied predecessor is retained, and the numeric age/width transport is correct. No specification problem was found. The reviewer executed zero compiler, provider, checker, inverse-search, or rank-computation runs.

Reviewed source: `SevenFourTwelveRParents.lean`, 7716 bytes, SHA256 `773a11b6b247d0d0791e958a871de6cf322a8578da3cae88990ad031c68ea568`, Git blob `d07ac77e170ed1a4b38612778df5a8d2ac24f4fb`.

Namespace: `P196.Direct196Nongrowth.SevenFourTwelveRParents`. Reviewed definition/endpoints: `SourceProfile`, `raw_seven_four_twelve_source_profile`, and `canonical_seven_four_twelve_s_parents`.

## Raw statement and complete incoming modes

The raw endpoint assumes a supplied `Admissible N s` and the exact actual-output predicate

```lean
DecimalPrefixObstruction.Prefix
  (nextColumns s N) (nextWidth s N) 7 4 12
```

It imposes no incoming-mode hypothesis. The terminal carry is bounded by1. If it is nonzero, the proof treats the growing mode: outer output7 forces `s0=16,c1=1`; output4 at the next position then contradicts the actual low-carry recurrence. Therefore terminal carry0 is a conclusion, not an unproved branch restriction.

The nongrowing equations force the same source prefix `[3,12,5]` and every low/reflected carry through index3:

| Quantity | Exact value |
| --- | --- |
| Terminal carry | `carry s N=0` |
| Source prefix | `s0=3,s1=12,s2=5` |
| Low carries at indices0,1,2,3 | `[0,0,1,0]` |
| Reflected carries at indices0,1,2,3 | `[0,1,0,1]` |

All entries use the actual functions `carry s` and `backCarry s N`; there is no separate guessed fringe. The first-three-coordinate result agrees with the retained original saved rows3185–3187, whose Q-predecessor branches all lead to this common S prefix. The module proves a general three-column statement and does not claim a complete five-column S-tail classification.

Short widths are covered by the existing `input_width_ge_four` theorem, applied to the actual admissible output and the unequal target coefficients7≠12,4≠12. It derives `4≤N` before any arithmetic recurrence through index2 is used. Thus a source-width assumption is not silently added.

## Canonical supplied-row contract

The wrapper's supplied S is exactly `Canonical (orbit n (t-1)) s N`; its supplied R is exactly `Canonical (orbit n t) r L`. Its premise `1≤t` justifies `t-1+1=t`. No positive-seed hypothesis or additional orbit-age assumption is introduced.

From the current prefix and admissibility, the existing symmetry theorem gives `L≥5`. The canonical next-step bridge and uniqueness retain the complete map to the same supplied R:

```lean
∀ i, i<L → nextColumns (columnSum s N) N i=columnSum r L i
```

The raw theorem applies to the actual source `columnSum s N`. Proved terminal carry0 gives `N=L`; the conclusion also retains `nextWidth (columnSum s N) N=L` and `SourceProfile (columnSum s N) N`. Therefore the contract implies `N=L≥5`, with the complete same-source profile and all valid output positions preserved.

The auxiliary next-step canonical representation is used only for comparison with the supplied R. It does not replace either row or require equality beyond the valid width. The width5 bound is a valid lower bound, not an assertion that width5 is realizable.

## Existing verification evidence

The author's stable source hash matches all observed receipts:

| Stage | Receipt | Exit | Elapsed seconds |
| --- | --- | ---: | ---: |
| Compile | `logs/compile_v1.result.json` | 0 | 2.656599437992554 |
| Same-object kernel replay | `logs/replay_v1.result.json` | 0 | 1.9343422950041713 |
| Imported expanded audit | `logs/audit_v1.result.json` | 0 | 0.7309449989988934 |

The object SHA256 is `d342782acd7cbfafd743d0a4526ec779dc8439c969e8d22adea31d46028d0c66`. Replay and audit receipts record unchanged object identities; all stages record unchanged providers. `SourceProfile` uses no axioms; the two theorem endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. The reviewer read this evidence without repeating its execution.

## Composition boundary

The result supplies S at the original predecessor age of R, with no dropped mode. It does not alone exclude S. Applying the separately checked `[3,12,5]` after-two-step obstruction requires its explicit positive-seed and S-age≥2 hypotheses. The R-parent theorem permits `t=1`, placing S at age0, and does not claim those terminal hypotheses automatically. Longer-chain composition must retain the original age guard and separately handle any earlier original-orbit cases.

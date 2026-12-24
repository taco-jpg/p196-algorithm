# Prior119 wrapper3: combined source review

**Canonical2 plus FirstHit1: all three source/API reviews PASS; native verification remains PENDING.** This checkpoint preserves the two completed independent reviews from the exact researcher95 source commit `6a917a6c490a4d2b7d25eab24fd90975665f0124`. It grants **zero new theorem acceptance**.

| Reviewed wrapper | Public endpoints | Source SHA256 | Status |
| --- | ---: | --- | --- |
| `P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical` | 2 | `a67d5d16175fa85c6df98d43c836094e05bbf99dfe0f5245a2ee0d5d3a313017` | Source/API PASS; native PENDING |
| `P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit` | 1 | `10a2cd9b5d17fdd25b9a952be025416634390938d6ebbbe32e8e7570c15a35ec` | Source/API PASS; native PENDING |

The exact declaration namespace of the FirstHit endpoint is `Direct196Nongrowth.OuterElevenNinePriorFirstHit`; `COMBINED_REVIEW.json` preserves all three complete declaration names. The two pre-existing core endpoints are reused from their completed source review, with status **REUSED / SOURCE_API_PASS / NATIVE_PENDING**. Core2 is not asserted to be a Lean-accepted dependency.

## Preserved mathematical interface

The FirstHit result keeps **12 supplied premises unchanged** plus **one conditional field**, for **13 fields** total. The original `StrongEntryProfiledRun t L k W d e g` record is retained intact, including its nested incoming, profile, sibling, terminal, 和 width data. The additional field applies only when `k = 3`, `columnSum g W 0 = 11`, 和 `columnSum g W 1 = 9`.

The earlier rows keep the same physical digits, widths, 和 times: U is `u,A` at `t−6`; T is `v,B` at `t−5`; R is `r,C` at `t−4`; incoming Q remains `g,W` at `t−3`. The postgrowth row remains `e,L`; the final source remains `d,L` at `t`, with the first palindrome at `t+1`. The incoming Q coefficients are not replaced by postgrowth S coefficients.

The source-review conclusion retains only the following **necessary** prior-clock alternatives:

| U/T/R clock | Outer coefficients U/T/R | Width equations |
| --- | --- | --- |
| `000` | `1, 2, 5` | `B=A`, `C=A`, `W=A` |
| `010` | `7, 14, 5` | `B=A`, `C=A+1`, `W=A+1` |
| `100` | `11, 2, 5` | `B=A+1`, `C=A+1`, `W=A+1` |

Common bounds are `3 ≤ A` 和 `4 ≤ W`. These source reviews assert neither realizability nor sufficiency of a case, no branch exclusion, 和 no P196 verdict.

## Exact preserved evidence

`canonical_review/` contains the completed 2-endpoint report, full exported types, source/API mapping, 和 its comparison script. `firsthit_review/` contains the completed 1-endpoint report, full theorem/result/audit types, 和 the original 13-field mapping. `source_inputs/` preserves owner95's exact wrapper/core sources, expanded imported audits, source identities, historical status files, 和 reused core review. `api_sources/` 和 `accepted_sources/` preserve the supporting immutable source copies already inspected by the reviewers. The latter directory name records existing upstream provenance; it does not promote the pending prior119 core or wrappers to native acceptance.

No proof source was edited, no review script was rerun during packaging, 和 no native/compiler/checker/solver or accepted-object operation occurred. The source commit is a documentary locator only; the checkpoint has one parent, without grafting additional ancestry. Later owner-managed native results must remain separate from this source-only review checkpoint.

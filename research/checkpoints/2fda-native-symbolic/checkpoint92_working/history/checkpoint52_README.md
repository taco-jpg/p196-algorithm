# P196 — checkpoint 52

**P196 remains unresolved.** This snapshot admits the completed original unbounded-family proof, preserves the original failures, records the single C14 activation, 和 saves the new carry-analysis sources.

## Accepted authority

The cap registry remains **335 source/object pairs**, with171 post-v13 modules 和430 audited cap endpoint symbols. The separate causal registry is now **45 pairs**. The added pair is `P196.CausalPastResidualFiveUnbounded`, with2 audited public endpoints. These ledgers overlap in dependencies 和 must not be added together.

The prior44 causal records remain unchanged. The added source is `981b8595b4b220076b25b6bc57ef31e722978422` (22,054 bytes); its original object is `b477b85c282347fcc05943550f4cdc8b93e43ddd` (1,184,760 bytes). Root checked56 terminal conditions, including the strict build, replay of that same object, imported endpoint audit, all44 original input-pair metadata, 和 original control identities. Both endpoints use only `propext`, `Classical.choice`, 和 `Quot.sound`.

Authority: [causal45 registry](accepted/ACCEPTED_CAUSAL45_REGISTRY.json), [cap335 registry](accepted/ACCEPTED_CAP335_REGISTRY.json), 和 [original terminal admission](causal03_fix01/ORIGINAL_TERMINAL_ROOT_ADMISSION.json).

## Completed unbounded-family theorem

For every natural parameter $u$, the positive constructed witness has decimal width $99+132u$. Its first3 orbit residues modulo99 match196 at times5,6,7. After2 actual steps it belongs to the residual-five fiber with parameter $48+66u$. It is nonpalindromic at times0,1,2,3 和 palindromic at time4.

Thus arbitrarily large widths survive this weakened residue/history filter while reaching a palindrome. A width cutoff cannot turn that filter into an infinite-avoidance certificate. The theorem does not assert complete past-carry agreement or membership in196's actual orbit.

Exact source, object, stage receipts, logs 和 endpoint audit are retained below `causal03_fix01/original/unbounded/`. The original run is **51808391070, attempt1**, source commit `324a73da7341d89fb22785ebe6fbc9f375522275`, final report commit `67aae5ea293f4812d02b263979aac42daee63281`. **Never rerun it.**

## Preserved boundary failure 和 reviewed repair

In that original run, `ResidualFivePastPrefix` failed at line145; `ResidualFiveFourthPastBoundary` was consequently blocked. Neither is admitted. Their original `sorryAx` diagnostic output remains failure evidence.

The reviewed source successor adds only:

```lean
change 12 = 12 + carry q (L - 2) at he1
```

The accepted no-overflow column identity, after the existing substitutions, is definitionally equal to this equation. The unchanged `omega` receives the additive equality needed for cancellation. An additional carry hypothesis is unnecessary. Checkpoint51's earlier first-observation wording is preserved as history; this snapshot records the corrected diagnosis.

All22 declaration headers,3 printed endpoints, imports, options 和 every other source byte are unchanged. Source `dcc8be1509e8196fa13db503e123189eceb40772` remains **strict pending**. See [the independent root review](causal03_fix01/pastprefix_repair/ROOT_SOURCE_REVIEW.json). A separate fresh boundary-only gate is being prepared for2 targets/5 prints; the accepted Unbounded target is excluded.

## C14 original verification

| Item | Exact value |
| --- | --- |
| Source commit | `650363f250ef2ef8a2773764ac1602542fe68107` |
| Parent | `44302b96aff3b5a274a5d9e8be4b0a9edbcc354a` |
| Root tree | `a8a95c41d6cb55817c75d97be1d1616771b92af5` |
| Branch | `research/2fda-hosted-registry-continuation14` |
| Original run | 51812035747, attempt1 |
| Frozen inputs | 334 pairs /668 members /213,341,135 bytes |
| New targets | 15 sources /44 endpoint prints |
| Groups | corridor7/20; five_five7/22; diagnostic1/2 |

Root activated this branch once after two absent-ref checks 和 exact commit/ref verification. **Never rerun the original attempt.** Its queued activation observation is preserved. The later job observation has the corridor checkout in progress, with the other groups queued. This snapshot admits no C14 output.

The complete reviews cover1688 inner checks,948 outer checks 和33 root checks. Root freshly decoded all26 outer records, bound all516 control declarations to the reviewed inner inventory 和520-file CI tree, verified both directions of the workflow/pins changes, 和 checked every unchanged sibling scope.

Currentcap335 和 causal45 remain outside this frozen334-input gate. Historical327/654 receipt names do not alter the enforced334/668 counts. The9 restoration stages reuse accepted pairs; accepted proofs are not rebuilt as new results. See [activation](continuation14/ROOT_ACTIVATION.json) 和 [root's final review](continuation14/ROOT_FINAL_REVIEW.json).

## New carry sources

[EightBulkTwelveThreeFivesPredecessors.lean](general55/twelve_three_fives/EightBulkTwelveThreeFivesPredecessors.lean) forces $w=18$ for an original positive304*k returning family with full root suffix $[w,12,5,5,5,1,4]$. It retains the actual phase3 和phase5 prefix carries. Its302 lines contain14 theorems 和3 printed endpoints, including cap-only 和 bulk-backed existence consumers. Independent source/API/mathematical review passed37 checks. **Strict verification is pending.**

The saved13-branch source restricts the preceding coefficient to0,5,9, with correlated opening profiles. The new [zero-predecessor exclusion source](general55/zero_thirteen_three_fives/EightBulkZeroThirteenThreeFivesExclusion.lean) contains384 lines,22 theorems 和3 prints. It excludes0 through the actual longer opening 和 closing prefixes, then derives the remaining5/9 alternatives. Its exact source 和 provenance were fetched; **independent source review 和 strict verification are pending**. Further nine-prefix research continues separately.

The general55 dependencies are in C14. These new12/13-branch sources are not silently added to that frozen target list. None is counted as compiled merely because a source review passed.

## Other scopes

Causal04 remains an exact44-input,2-target,4-print cut over checkpoint50. Its complete inner review passed466 checks; the outer packet is frozen 和 undergoing independent review. It does not consume the newly admitted causal45 pair. Its6 lossless inner parts, transport, complete inner review, frozen outer intake 和 outer packet are retained under `causal04/`.

C15 selection is being prepared from original C13's remaining33 targets/73 prints over335 inputs. It uses the reviewed Thirteen 和 Seventeen repairs, excludes completed `FiveEighteenTwelveExclusion`, 和 excludes C14 outputs, causal targets 和 the new12/13-branch sources. C15 is not yet frozen or activated in this snapshot.

## Recovery 和 limits

The parent is `4f62b2d6fe6477c1784f2207a57545aef0fdd846`. Its exact state, README 和 manifest remain under `history/checkpoint51_*`; all inherited artifacts are retained.

[STATE.json](STATE.json) is the continuation ledger. [MANIFEST.json](MANIFEST.json) binds every artifact by path, size, SHA256 和 Git identity, excluding itself. Immutable original run/report IDs take precedence over historical status labels.

Native process creation remains unavailable. Root uses bounded V8 decoding 和 GitHub objects; actual Lean verification occurs only in the reviewed original hosted runs. Native AST execution, local proof execution 和 fresh offline raw668-member rehashes are not claimed. Git is authoritative under the repository-work storage exception. Library mirrors after checkpoint36 remain pending.

The goal remains a complete verified resolution of actual decimal196. Local cap restrictions 和 counterexamples to weakened filters do not establish that resolution.

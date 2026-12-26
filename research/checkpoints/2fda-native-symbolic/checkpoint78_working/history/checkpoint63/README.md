# P196 native-symbolic checkpoint63

**Actual decimal196 remains unresolved.** The current verified ledger contains357 cap modules,193 post-v13 modules,480 audited cap theorem endpoints, 和49 causal modules. This checkpoint preserves the original C20 run, its seven successfully verified modules, its one failed module, 和 its two blocked successors. All new mathematical sources that have not completed strict Lean verification remain explicitly pending.

## Verified original C20 results

The [357-pair registry](accepted/ACCEPTED_CAP357_REGISTRY.json) preserves every previous352 pair record 和 its order. The first admission added [two repeated-ten modules](original20/ROOT_REPEATED_TEN_ADMISSION352.json); the second added [five prefix modules](original20/ROOT_PREFIX_ADMISSION357.json). These are exact source/object pairs from original run51847153973, attempt1, source commit103f5a9499c7121afd2d6bbf0080d4d3679b9655.

| Group | Accepted modules | Audited endpoints | Failed | Blocked |
| --- | ---: | ---: | ---: | ---: |
| repeated_ten | 2 | 3 | 0 | 0 |
| prefix | 5 | 11 | 1 | 2 |
| Total | 7 | 14 | 1 | 2 |

Every admitted target passed strict Lean4.19.0 compilation with warnings treated as errors, official replay of the same generated object, 和 imported-endpoint axiom audit. Only propext, Classical.choice, 和 Quot.sound occur in the audited endpoints. The batch itself remains **completed/failure**. No original job was rerun to change that record.

The repeated-ten [Root audit](original20/repeated_ten/ROOT_DATA_AUDIT.json) 和 [independent review](original20/repeated_ten/INDEPENDENT_REVIEW.json) bind29 original raw records. The prefix [Root audit](original20/prefix/ROOT_DATA_AUDIT.json) 和 [independent review](original20/prefix/INDEPENDENT_REVIEW.json) bind63 compact raw records plus four separately captured original failure records. Root admission checks total430 for repeated_ten 和519 for prefix; independent original-data checks total5944 和6172 respectively. The earlier three repeated-ten agreement checks are recorded separately.

The newly verified results constrain actual prefixes at the first crop, exclude the two-ten-three-fives returning opening, exclude the original seven-or-sixteen-ten-three-fives opening, 和 establish the opening constraints needed by the six 和 eleven branches. Each statement retains its formal hypotheses about actual windows, prefixes, carries, 和 returning caps. These cap results do not establish that the decimal196 orbit enters the required family.

## Minimal repair of the failed arithmetic source

The original [failed source](original20/failure/ThreeTenThreeFivesArithmetic.lean), [compiler log](original20/failure/strict-build-5.log), [build receipt](original20/failure/strict-build-5.json), 和 [target receipt](original20/failure/target-5.json) are preserved. The only reported errors are unnecessarySimpa warnings at lines155 和172.

The [successor source](c20_arithmetic_repair/EightBulkThreeTenThreeFivesArithmetic.lean) replaces exactly those two uses of simpa with simp only. Both branches already fix the relevant carries, leaving closed numeral equalities. Its [Root review](c20_arithmetic_repair/ROOT_REVIEW.json) verifies exact forward/reverse reconstruction, all31 unchanged theorem headers, the unchanged public endpoint, 和 both scalar equalities.

The [corrected provenance](c20_arithmetic_repair/PROVENANCE.json) repairs an accompanying declaration-count error: there are30 private theorems 和 one public theorem, not24 total. The [historical provenance](c20_arithmetic_repair/HISTORICAL_PROVENANCE.json) remains available. The source bytes did not change during that metadata correction. **This successor has not yet passed a new strict compilation.** Its two originally blocked consumers remain pending.

## Whole six branch: reviewed source ready for strict verification

The existing [whole-w6 source](u10_six_ten_opening/EightBulkSixTenThreeFivesOpeningExclusion.lean) covers the entire original returning suffix [6,10,5,5,5,1,4] for every positive k in a304*k return, with an arbitrary genuine prefix. Its full Root source/API/mathematical review was already preserved in checkpoint62. The C20 admission now supplies all its prerequisites as accepted exact objects.

The argument uses the actual opening rows: the first coefficient B must satisfy B>=7; the exit carry of its genuine prefix gives B<=9; a later row forces a coefficient at least10 while the corresponding actual prefix again forces it below10. This is still a **reviewed Lean source**, awaiting its own strict build, replay, 和 axiom audit. The prior source 和 review were preserved without duplication or mathematical changes.

## Further eleven-branch constraints

The new [original predecessor alphabet](u11_opening/EightBulkSixElevenTenThreeFivesOpeningPredecessors.lean) treats the actual suffix [u,6,11,10,5,5,5,1,4]. Three genuine opening rows restrict u to3,4,8,9,12,13,17,18; the u=9 branch also requires the actual initial prefix carry to be zero. The [independent review](u11_opening/INDEPENDENT_REVIEW.json) covers534 data/API checks,20 mathematical checks, 和725 finite scalar cases. It establishes a necessary condition in source form; strict verification is pending.

The existing eleven/six closing profile now has a complete [independent review](u11_closing/INDEPENDENT_REVIEW.json) 和 [audit](u11_closing/FULL_DATA_AUDIT.json):167 checks 和386 finite scalar cases. Its exact source remains unchanged 和 strict pending.

Two additional sources use only prerequisites already in the frozen345 registry:

- [Phase-nine double-ten obstruction](phase_nine_obstruction/EightBulkPhaseNineTwoTensObstruction.lean): an actual phase9 suffix [10,10,0,2], followed through the genuine edges to the second crop, contradicts the accepted terminal alphabet. Its [review](phase_nine_obstruction/INDEPENDENT_REVIEW.json) has150 checks.
- [Second-crop four-prefix options](second_crop_four/EightBulkSecondCropFourPrefix.lean): actual phase15 [a,4] with the required actual edges forces (a,c15) to be (10,0),(11,0),(12,1),or(13,1). Its [review](second_crop_four/INDEPENDENT_REVIEW.json) has180 checks.

Both remain strict pending. Their source/API reviews retain the actual prefix carry; neither asserts that a free choice of local carry represents the original orbit.

The newer [phase-three reset helper](u11_third_reset/EightBulkSixElevenThirdPrefixReset.lean) 和 [original-family consumer](u11_third_reset/EightBulkSixElevenPhaseThreeProfile.lean) combine the opening profile with the phase-nine obstruction. In the proposed actual row3 P3++[a,14,10,5,2,5,5], they force7<=a<=9 和 exitCarry(P3)=0 beforea. Their [shared API binding](u11_third_reset/EXACT_API_BINDING.json) preserves19 sources 和38 declaration bodies. At this snapshot these two new sources await independent source review 和 strict verification. No whole eleven-branch exclusion is claimed.

## Frozen continuation21

The [source cut](continuation21/SOURCE_CUT.json) contains13 targets 和39 printed endpoints against the unchanged345 accepted pairs. Its parent is checkpoint62 commit6107c1ab5a636af2825c54784bed3ddf6af55d75. The newly admitted C20 objects have not been inserted into that frozen cut.

The [Root selection review](continuation21/ROOT_SELECTION_REVIEW.json) has220 checks. The [Root narrow runtime review](continuation21/ROOT_NARROW_REVIEW.json) has67 checks; the edits preserve the existing restoration stages 和 strict runtime limits. The [complete inner intake](continuation21/COMPLETE_INNER_INTAKE.json) binds802 leaves:760 inherited records, including five relocations, 和42 new records. The [transport](continuation21/COMPLETE_INNER_TRANSPORT.json) preserves its three exact text parts.

At the checkpoint freeze, independent complete-inner review 和 complete outer/deployment review are pending. No C21 execution or accepted result is claimed here. Later seals 和 any activation belong to a subsequent checkpoint.

## Continuity 和 reproducibility

The [STATE](STATE.json) is the machine-readable continuation record. The [MANIFEST](MANIFEST.json) accounts for every checkpoint artifact by Git blob, SHA256, size, 和 mode; its own file is intentionally excluded from its artifact list. The [checkpoint62 state](history/checkpoint62/STATE.json), [README](history/checkpoint62/README.md), 和 [manifest](history/checkpoint62/MANIFEST.json) preserve the previous snapshot.

The original C20 source/runtime wrapper is preserved under continuation20. Its complete inner review, complete Root outer review, exact runtime plans, 和 original output records are retained. The original report chain is source103f5a94 -> repeated-ten report98c8992d -> prefix reportf8623db0.

Native execution remains unavailable before process creation. Existing accepted proofs were not rebuilt or replayed during evidence review or admission. Current work uses exact Git objects 和 separate hosted strict runs for new sources. The repository's full active catalog/main integration gates have not been claimed; publication remains in isolated research branches. Library mirrors after checkpoint36 remain pending.

The live research objective is unchanged: resolve actual decimal196. The cap-family results, strict verification work, 和 actual-orbit connection remain distinct obligations.

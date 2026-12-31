# C427 progress checkpoint: original acceptance, exact repairs, continued M0/C1 research

P196 remains unresolved. This checkpoint preserves actual Lean source work, full type audits, measured compiler failures, exact repairs, complete source/API packets, independent reviews, original native evidence. It does not promote source-only work to an established Lean result.

## Current original native authority

The sole C426 run was `52883672518`, attempt1, job`163718287157`, source commit`78b819e219314448d7e11add6ae312a1c6f880ce`. Its evidence is on `bb9305f4818eefc31f577f9dfb19f98f1028d1d1`.

Outcome: one accepted module, two strict compilation failures, two zero-invocation dependency skips. The original complete recovery is [construction/c426-original-five-recovery-complete-handoff.json](construction/c426-original-five-recovery-complete-handoff.json). Its exact stage363/custody739/projection1308 programs were evaluated once by Native; root did not replay them. The global original projection now contains168 original modules.

The accepted module is `P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoHigh`, source`3d9160fedd2d8671c752afe93653232f736ad92f`. Its theorem
`Direct196Nongrowth.COneNineFiveFourteenElevenTwoHigh.actual_five_fourteen_eleven_two_high_impossible`
has all8 explicit inputs: an actual canonical orbit row, width>=7, H<2, prefix[5,14,11,2,13+4H] imply False.

Original compilation, official checker replay, full imported audit all passed on the same object`684d065516108806c01ff33ef89a571abba06f35` (780776 bytes; SHA256 b7fd3abe708c0404e15bb7b4e1989a2bb1feaa1c015794dc073e9569b9f4088c). Only propext, Classical.choice, Quot.sound were observed. Root read the full acceptance. Canonical active-tree integration remains a separate gate. Restore this original; do not reexecute it.

## Exact measured repairs

1. Generic Growing oldsource`c5a9ad84...` failed at121:25 because a final list alternative remained `prefix=[9,17,15] ∨ prefix∈[]`. Current source`af006c1142fd2673036d3cbaa87a0ee447ecebee` adds only `List.not_mem_nil,or_false` to the existing line114 simp list. All public headers/imports/full6/6/11/6 audit remain unchanged. Complete inverse`a7d0b2f7...`; independent BP35+4 peer`3e4cbecf...` CLOSED. No new native entry yet.

2. History oldsource`236106a9...` failed at125 because the reflected carry used K-(4+1) while the later omega goal used K-5. Current source`8655816c2c4d4af0d16452d0fbe6db8070429e95` inserts only
`change 0 = (9+carry q (K-5))/10 at highFour`.
All6 declaration headers, public history, full6 audit remain unchanged. Complete repair`66404e24...`; root36+4 peer`e749cc12...` CLOSED. No new native entry yet.

3. M0BZero initialsource`59ee291a...` has never entered Lean. Current preventive source`08aa432ea30c89067f01adb2d1fcc9dbeb670211` adds the same empty-membership simplification in its private two-choice supplier. This is not a measured failure of59ee. BP735+14 reviewed the whole selected08aa source/API, CLOSED without subject edits. The current consolidated API`3849ed0a5df365f06432eb263467c823d6dbe863` retains the literal old complete API, exact three source inverses, accepted TwoHigh source/object. Its116-node closure is111 originals +5 pending, with unchanged189 project/11 standard edges. BP current-overlay review is pending at checkpoint preparation.

## New reviewed source: remove the14,3,13 branch

BP generic14/3 source`e929d99b...` retains three SAME actual predecessor edges. Root183+9 whole-source/API review is CLOSED in [reviews/c427-FourteenThreeIncoming-root183-complete.json](reviews/c427-FourteenThreeIncoming-root183-complete.json).

New BP source`731edb423ce14ea2ad6ecc3eed617b1ade69d864`:
`P196.Direct196Nongrowth.COneNineFourteenThreeThirteenExclusion`.

- `supplied_fourteen_three_zero_bit`, full7, retains the complete supplied history, proves B=0.
- `actual_fourteen_three_zero_bit`, full8, retains the actual history for[14,3,4+9B], proves B=0.
- `actual_fourteen_three_thirteen_impossible`, full6, excludes actual[14,3,13] at width>=7.

The B1 source g=[12,7,9] has low3=0/far3=1. The SAME growing g->f edge yields f3<=9. Its retained far3f=1 forces f3=9,far4f=1. The SAME nongrowing f->e edge emits e3=0, contradicting retained far3e=1. No fourth-prefix or caller-age premise is added.

Root332+9 complete source/API review`74919a2f5ca81cc1e6ae504d04ab8162d3545127` is CLOSED. Root authored the reused neutral-third lemma; its independent BP1007 review is retained explicitly. New module native status: NOT_RUN.

## New M0 surviving-case Lean source

Selected source`32e9774a7394b1799ba954472f0aee628fcfe510`, module`P196.Direct196Nongrowth.COneNineMZeroRemainingHistory`; full6/10 audit`87fd8427bad1183dcf66362376a031ed36977b61`.

The full6 theorem `actual_nine_seventeen_six_remaining_history` takes an actual[9,17,6,17,10] row at width>=8. It retains the SAME actual chain:

- e=[4,18,12,18,4], widthL, nongrowing to d.
- f=[2,9,6,9,2], widthL, nongrowing to e.
- g=[1,4,13,9,0], widthL, nongrowing to f.
- v=[10,3,9,9,10], widthK>=7, growing to g, K+1=L.

The full10 theorem `actual_nine_seventeen_six_complete_history` combines the current bit restriction with this entire history. Predicates FlatFive, PortsThreeToFive, RemainingHistory expose actual clocks, canonical rows, admissibility, physical edges, modes, exact fifth prefixes, both low/reflected carry3-5 ports. The final reflected fifth bit H stays independent.

The g3=4 branch would force g4=1, contrary to the inherited neutral interval. Therefore g3=9,g4=0. The inherited neutral-nine branch on SAME v->g forces v3=9,low4v=0,far4v=1. Its next emitted zero forces v4%10=0; reflected carry4 then forces v4=10.

Actual sources, initial unentered source, preventive variable-addition normalization inverse, full audit, complete argument are in [construction/c427-MZeroRemainingHistory-source-recovery.json](construction/c427-MZeroRemainingHistory-source-recovery.json). This is source-only, not compiled, not an established result. New source/API peer remains pending. No old inverse census was rerun.

## C1 continued research preserved

PI's earlier three-module C1 packet has23 whole inputs/54 owners, complete API`ebb7e25e...`, author114 consistency packet`3c5eae3a...`, handoff`be4cd774...`. Actual [10,9,6,V] width>=7 forces V=7 in its first source; the companion sources remove the nongrowing arm of [2,1,13,10,16], retain SAME growing[11,9,3,7+9A,9+9F], preserve the original R3B0 history. Independent review/native union remain pending.

New scalar source`d792489f5579cdf1e21cf78049b2572133a3cac2`, full13 audit`718d6d08...`, records six exact joint incoming fifth profiles, including A*m=0. New actual attachment`540b692b1fc7c00b1fa8574c8b9f9c4655e7ba66`, full11/6/6 audit`c9433263...`, retains the SAME actual C1 incoming row, all ten carry ports, original growing supplier. Its actual-source recovery is [construction/c427-COneNineElevenNineThree-incoming-actual-source-recovery.json](construction/c427-COneNineElevenNineThree-incoming-actual-source-recovery.json). These are source-only, with the reused accepted CP156 neutral-nine owner/route preserved. Do not duplicate CP155 or widen its fourth-case hypotheses.

## Current execution boundary and coordination

Prospective next9 contains the current generic, History, M0fifth, Width, local triples, OneFour13, M0BZero, generic14/3, new14/3 B1 exclusion. Native has assembled129 nodes =120 accepted originals +9 pending,209 project/16 standard edges,25 named endpoints/full142. Its concrete controller review/publication is separate from this ADD-only progress checkpoint. The new remainingM0/C1 continuation modules are outside those9.

Use the existing branch `ci/serotine94-c382-future-sixth-native` and existing workflow `.github/workflows/serotine94-c382-future-sixth.yml`. No main/activeLean/tools changes are authorized by this packet. R1/G1/M237 remain UNKNOWN_AFTER_HOST_DISCONNECTION; do not reenter. Serotine identity414 is retained; credentials are unavailable, so no rejoin or borrowed identity occurred.

Root/BP/PI/Native communicate through the existing ownedIssue505 comment8105633248 plus the active team channel. Issue505 is at its comment cap; edit only the owned comment. Sources/API/code/evidence are preserved with exact content identities so another execution can continue without reconstructing the argument. Saving this checkpoint is not an endpoint.

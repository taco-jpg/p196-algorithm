# CP246 mathematical results

P196 remains unresolved. These are conditional theorems for the same actual scalar rows, cap predicate, allowed base in {0,80,160}, and width. They do not construct an actual 196 entry or close the full W20 Construction.

## New verified exclusions

Source P196/W20ScalarT240/Terminal77FourEightFifth.lean, blob 12e57a7c258110c8db4002162ca10ed101045acc:
- caps_phase77_3248_fifth_selected: width >= 5, actual Q77 prefix [3,2,4,8,t], t >= 3 imply t = 4 and actual H77(5) = 1.
- caps_phase77_3248_sixth_lower: width >= 6, prefix [3,2,4,8,t,z], t >= 3 imply z >= 11.
First native PASS in 4.077276 s, two clean axiom audits.

Source P196/W20ScalarT240/Terminal76FourThirteenClosed.lean, blob 1c6e55825df347a5d49db7e651363a9476c90283:
- caps_phase76_1204_four_thirteen_excluded: width >= 7 and actual Q76 prefix [1,2,0,4,p], p = 4 or p = 13 imply False.
- caps_phase76_12044_excluded and caps_phase76_120413_excluded are individual consequences.
First native PASS in 4.581741 s, three clean axiom audits.

The proof transports one actual phase76 edge into the selected phase77 fifth coefficient. The source sixth becomes zero, or in the thirteen case a genuine nine branch whose linked carry is retained. The next sixth is then <= 10, contradicting the verified >= 11 lower bound. Accepted arithmetic and actual row producers are reused. This bypasses the timed-out full actual cover targets; it does not retroactively compile those sources.

Independent review: 449 source/API checks plus 26 native-receipt binding checks; no amendment. Review blob d3c060d88654c5399da7ee700ca17da09498e9c3.

## Remaining third branch

Source Terminal76FifthThreeReturnActual.lean, blob 4165e8df1c2d7bdbd292e086b164129b826cbed9:
- Terminal76FifthThreeReturn.caps_phase76_12043_return_profile.
For width >= 6, actual Q76 prefix [1,2,0,4,3,w], obtain x <= 8, the correlated ThreeReturnProfile in the SAME actual cuts, and next-base prefix [17,3,6,10,x].
First native PASS in 26.549409 s, one clean axiom audit. It uses the accepted repaired actual supplier fad483 and accepted return algebra 55a613. No independent edge reconstruction.

## Preserved execution history

Original actual 8d8896 timed out after 1200.121665 s with no audits or object. Original actual 9f7992 timed out after 1200.033110500 s with no audits or object. Their failed receipts remain distinct. Repaired thirteen supplier f4eeb65 is now authenticated: one retained import-root setup failure, followed by an environment-corrected PASS in 17.894122 s with three clean audits. The main width7 exclusions above do not depend on that repair.

Every precise source, native receipt, object transport, API contract, and retained historical identity is indexed in ARTIFACTS.json. New width7 third-branch refinements remain separate pending work.

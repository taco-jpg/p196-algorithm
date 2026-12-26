# NineFourteenOneEleven: proof-local compile repair

## Observed failure

Root's original run 51928173233 / job 160550880822 accepted the first selected module through compile, replay, and its full imported audit. The second compile failed at the final omega in private growing_one_fourth, line 365. The diagnostic reported no usable constraints. Printed sorryAx from that failed elaboration is not acceptance. The third selected module was not attempted.

Root owns the closed original endpoint and is publishing the saved evidence. This repair used the already-published source and the exact diagnostic relayed by Root; it did not request any original log, artifact, archive, validator, or native proof process.

## Exact repair

Only the body of growing_one_fourth changes. Its complete statement is unchanged:

Given x<=18, binary c,d,e, d=(x+e)/10, and
(x+c)%10 + (2+9c+d)%10 = 1,
prove c=1, d=0, e=0, x=9.

The same eight binary c/d/e cases remain. Seven are contradictory. In the unique consistent case c=1,d=e=0, the hypotheses give x/10=0 and (x+1)%10=0, hence x=9. The repaired proof gives omega only this scalar equality, then constructs the four conjuncts explicitly with three reflexivity proofs and that equality.

The seven contradictory branches retain their original scalar simplifications and omega. The repaired proof does not ask the failing final omega to synthesize the conjunction. The retry is still required to establish native acceptance; this source-level explanation is not a claim that a compiler result has already changed.

## Preservation

The full public ten-argument type and the entire public proof are byte-identical. All 40 declaration headers, all source bytes before and after the one private declaration, imports, options, namespace axiom-command placement, and the complete 3764-byte imported audit are unchanged. SOURCE_DELTA.json contains the exact old/new private body and full forward/inverse verification.

The baseline 260b source and its genuine a94bc8 source review remain preserved. The new pair is a proof-only successor. The already-accepted first module must not be executed again. No new caller premise or weaker conclusion was introduced.

## Status

The actual repaired source and full audit are immutable and completely read back. The author executed only structural/API/inverse checks, reusing the baseline mathematical review. There was no new scalar census, accepted-proof replay, source-level evaluator, native execution, or branch/ref mutation. Genuine differential source review and the original retry remain pending.

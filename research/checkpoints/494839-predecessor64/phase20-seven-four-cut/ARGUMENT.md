# Original20 [12,15,9,7,4] is excluded

Status: complete Lean source; independent source review, compilation, endpoint audit and canonical replay pending.

## Exact statement and scope

For original `capsB width rows=true` and independently `b=0`, `b=80` or `b=160`, the actual row at `b+20` cannot have `take 5=[12,15,9,7,4]`. The statement adds no width, carry or selected B-history premise. Accepted WidthSix supplies every depth used. The direct imports are the five accepted PrefixWindowCaps, ExceptionalHead, WidthSix, JointPhysical and MovingNineTail modules.

Write Qs for the actual row at b+s, a_s(i) for its zero-based coefficient, and H_s(k) for its original high carry. Every partial edge uses the corresponding actual H_s(k). The actual heads16,17,18,19 are17,10,1,6. The source16 left inlet is leftLow(b+16,cut(b+16))=1; its clock and advance are both1 for every allowed b.

## Original19 inverse of the forbidden phase20 prefix

The head/second equations for Q19 force second19=7 and H19(2)=1. The third output9 then gives third19=9 or14, with H19(3)=1 in both cases. The coefficient9 crossing is retained: third19=9 with H19(3)=1 emits9 after the high normalization wraps.

The fourth output7 forces fourth19=13. Its actual H19(4) is1 when third19=9 and0 when third19=14. The latter branch will be the only survivor.

## SAME16/17/18 restrictions

The second output7 on the actual18 edge gives second18=6 or15. The same original17 head/second equations pair these with:
- second18=6, second17=2, H17(2)=1;
- second18=15, second17=7, H17(2)=0.

For third19=9, the original18 third is3 or12; for third19=14 it is8 or17. These are initially paired alternatives, not an independent selected inlet.

If second18=6, the actual17 third inverse with H17(2)=1 forces third17>=11. But the SAME moving16 head fixes second16=2 or11, and target17 second2 forces third16=0, or third16=9 paired with second16=11 and actual H16(3)=1. In the zero case the next high summand is at most1; in the nine case it wraps to0. Thus third17<=10, a contradiction. This excludes second18=6 and fixes second18=15, second17=7 and H17(2)=0.

Target17 second7 now gives third16=5 or14. Its next output is at least4. The original17 third inverse under H17(2)=0 gives the paired tuples
(third18,third17,H17(3))=(3,1,1),(12,6,0),(8,4,0),(17,8,1).
The first is excluded by the lower bound. The third requires the full-edge witness below.

## Full original16 regular-nine witness

If third17=4, the SAME moving16 equation forces third16=14, fourth16=9 and actual H16(4)=0. Both surviving second16 alternatives2/11 give original lowCarry16(4)=1 for source16 prefix [17,second16,14,9]. The original17 inverse gives target H17(3)=0.

Apply the accepted moving_nine_tail_impossible theorem to the full original edge16->17 at depth4:
- source index3 is9;
- original source low carry at4 is1;
- original source high carry at4 is0;
- original target high carry at3 is0;
- source clock1 and advance1;
- 0<4<=width.

This is the regular moving obstruction. No stationary-clock inference, chosen inlet or partial-edge replacement is used.

Consequently only
(third19,third18,third17,H17(3))=(9,12,6,0) or(14,17,8,1)
remain.

## Final original18/19 contradiction

In the first remaining tuple, actual18 third12 makes its fourth output at most12: its high summand is2 or3 and the low residue is at most9. The already forced fourth19=13 excludes that tuple. Thus third19=14, third18=17 and actual H19(4)=0.

The actual18 fourth output13 now forces fourth18=5 or14. Hence the next original18 output, fifth19, is at least4; the high summand is5/6 or4/5, and the low residue is nonnegative.

On the other hand, the original19 fifth equation under [6,7,14,13] and actual H19(4)=0 must emit the forbidden target20 fifth4. It forces fifth19=1 and H19(5)=1. This contradicts fifth19>=4.

## Source and provenance

Eight complete structural helpers are copied byte-exactly from reviewed source2b99bf7b78f06741c9a7fd7175832f5c4e85766c. They provide output projections, bounds, prefix reconstruction, exact getD/high-carry recurrence and the original full-edge projection. Eighteen new bounded scalar lemmas and one full actual-row public adapter are supplied. HELPER_IDENTITY.json records every declaration hash.

The source uses only depths2,3,4,5 and original rows16 through20. Distinct depth carries remain distinct and are linked only by the exact original high_carry_step recurrence. All coefficient9 crossing cases are retained until their actual equation or the accepted full-edge obstruction excludes them.

## Verification and limits

Source bytes and metadata are durably saved and read back exactly. No Lean compiler, proof evaluator, solver, census, official replay, endpoint audit or archive operation was run. No cache, ledger, ref, active gate or frozen cohort was changed. This excludes one actual phase20 prefix; it does not exclude every B-third history or decide the finite Construction/P196 question.

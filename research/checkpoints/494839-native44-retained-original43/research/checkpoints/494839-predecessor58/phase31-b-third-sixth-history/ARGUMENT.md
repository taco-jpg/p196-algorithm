# Third B arm: two paired sixth histories

Status: complete source; independent source review pending; uncompiled and unreplayed.

## Original premises

For each independent b in {0,80,160}, retain original caps and actual prefixes31[8,10,10,9,13],27[14,13,6,8,11],25[8,12,10,7,12]. No width or suffix carry is supplied independently.

The existing B earlier theorem selects actual26[17,5,1,16,4] and actual H25(5)=0. The existing TenSevenEarlier theorem gives actual24 prefix [14,3,18,1,6,u], where u=6 or15, retaining its own paired actual23 history.

## Width and the actual24-to25 lower bound

Accepted WidthSix first gives width>=6. At width6, u is the actual24 scalar tail, equal to8/14/2 at b=0/80/160. Those values are incompatible with6/15, so width>=7 follows internally.

Let x be actual24 seventh and c=H24(7). Its same moving depth7 edge emits actual25 sixth v:
v=(x+u/10)%10+(u+(x+c)/10)%10.
For u6 the high summand is6 or7; for u15 it is5 or6. Thus v>=5. The two original24 alternatives and both actual H24(7) bits remain.

## Reuse of the shared actual26-to29 support

The separate Terminal31TenNineThirteenBSixthSupport public theorem gives:

| Actual26 sixth | Actual27 sixth | H27(6) | Actual28 sixth | Actual29 fifth |
|---|---|---|---|---|
|6 or15|10|0|1|4|
|8 or17|12|1|6|9|

Its complementary actual26 sixth9 branch has already been excluded on the same full original26 edge by the accepted stationary dual-nine-tail theorem. That proof is not repeated here.

## Actual25 inverse

The actual H25(5)=0 recurrence gives (v+H25(6))/10=0, hence v<=9. The actual odd25 sixth output is
(v+1)%10+(v+H25(6))%10=r,
where r is the actual26 sixth and belongs to {6,15,8,17} by the shared support.

With5<=v<=9 this leaves exactly(v,H25(6),r)=(7,0,15) or(8,0,17). The valid v9/carry0 crossing emits9, which is incompatible with the shared support; it is explicitly retained until that contradiction.

The actual26 carry recurrence, using its actual bounded H26(6), then gives H26(5)=1. No value of H26(6) is selected.

## Final paired histories

Common conclusions are width>=7, H25(6)=0 and H26(5)=1.

| Actual25 prefix | Actual26 prefix | Actual27 prefix | H27(6) | Actual28 prefix | Actual29 fifth |
|---|---|---|---|---|---|
|[8,12,10,7,12,7]|[17,5,1,16,4,15]|[14,13,6,8,11,10]|0|[9,7,13,17,3,1]|4|
|[8,12,10,7,12,8]|[17,5,1,16,4,17]|[14,13,6,8,11,12]|1|[9,7,13,17,3,6]|9|

All coordinates and carries are those of the same original rows. This is a necessary-history refinement, not a whole B exclusion or a P196 decision.

## Provenance

Six complete structural declarations are exact copies of corrected shared-support e8fa. Two new symbolic scalar lemmas and one public actual-caps adapter are new. The earlier working argument is retained as history; its proposed common tail step is now factored into the separately reviewed shared public support.

Compiler, replay, endpoint audit, solver, census, native constructor evaluation, cache, ledger, gate and ref operations: zero.

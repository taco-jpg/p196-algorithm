# Actual fourteen-head six-column closure candidate

Status: mathematical argument with complete raw-row Lean attachment draft. Full actual-chain composition and the two assigned growing lemmas remain uncompiled. P196 is OPEN.

Let a,b,c,u,v be bits and let the SAME actual row have
[14,2+9a,5+9b,4+9c,7+9u,2+9v], own width W>=6.
Reflection of first14 and last2+9v excludes W=6, hence W>=7.

Head14 forces its actual predecessor E nongrowing. Keep E's canonical t-1 row, equal width and full map. Original inverse uniqueness gives
E4=[7,1+4a,2+5b+10a,10(1-b)+(if c=0 then2-a else6)].
A growing head7 has second output>=6, excluding E's second1 or5.
Choose the SAME actual nongrowing predecessor F, retaining all fields:
F4=[3,10+2a,10+5a+3b,15(1-b)+2c].

F cannot have a nongrowing predecessor: its first two inverse columns [1,15+a] are excluded by original Slice01.actual_one_large_impossible, at that chosen actual row's own internally derived positive clock and width. Select F's actual growing predecessor G once; K+1=W, hence K>=6. Every subsequent restriction uses this SAME G and its complete map.

## First-four restriction: M193

If a=0, G starts[12,7+9x,3+3b+9y]. Fourth output has lower base-1 and upper base+10 for base3+3b. For b=0, actual15+2c>13; for b=1, actual2c<5. Thus a=1.
For a=1, the plus-nine balance forces second source18. If b=1, third source18 gives fourth>=8, excluding2c. Thus b=0. Third source6+9y gives fourth<=16, forcing c=0.

Fixed planned interface:
P196.Actual196NongrowthAdjacency.ThreeTenFamilyGrowingRestriction.growing_three_ten_family_bits
(q K a b c ad room mode aBit bBit cBit image4)
with ownK>=4, mode1, allbits<=1 and image4 above; concludes a=1 and b=0 and c=0.
It is still a planned source interface, not an established theorem.

## Closing six-column restriction: Receiver

The SAME E now has
E6=[7,5,12,11,13+4u,10u+5v].
The SAME F first five are
F5=[3,12,15,15,6+2u].
Its SAME growing source G starts[12,18,6+9x,9+9y].
Fifth output>=8 forces u=1.

Only now extend second nongrowing inverse uniqueness to six columns:
E6=[7,5,12,11,17,10+5v] has all outputs in1..17 excluding9, giving
F6=[3,12,15,15,8,5+2v].
This order avoids incorrectly using interior uniqueness at zero when u=v=0.

Fifth8 forces y=1, next source9, forward carry1 and reverse carry0.
The reverse transition through this9 forces the following reverse carry0.
The delayed sixth is at least9, contradicting5+2v<=7.
Receiver owns the pure F5 selector and F6 contradiction. Root owns the SAME actual E/F/G composition.

## Complete Lean progress

FourteenTwoFiveNongrowingRows.lean,17571 bytes, source576877960a049b05bee85feaf35f4c884acb3367, has all five required raw inverse attachments. Each uses original interior_nongrowing_unique and the24 displayed NoOverflow constructor cases. No accepted scalar proof is repeated. Original native qualification is pending.

M191 owns the complete SAME5779119 growing ancestry that supplies the original fourteen-head family. Incoming101415929 sourceadacd574 retains the SAME5779119 row and now has M193's sole277/0 source/API peer atad9f92d0cd3c42609c333adb158d32f888acf706. It remains native pending.

Accepted native147: SAME577 modebd959, object95f579a74801613a82139ba14b9276d8dce2f7ad, receipt87b05a2c7e511d48faace1a1ad111d6a8d760c71.
Accepted native148: growingboundsb7913, objectd0d3225b170ca7c051e5a192881e35f7c323bd70, receipt10747068b323539ed22ec5cc39fbdd4d1a4648a0.
Both have original run53093958113/job164411638778 all three gates, same object and permitted axioms. No accepted provider is rebuilt or replayed.

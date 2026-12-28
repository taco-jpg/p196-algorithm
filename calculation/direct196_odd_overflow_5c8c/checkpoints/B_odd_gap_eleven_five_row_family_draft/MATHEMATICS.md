# Candidate extension of the known m7 control

PRELIMINARY_ARGUMENT_FORMALIZATION_PENDING. Check existing m25/m35 and SixteenPumpBase sources for uniform coverage before assigning novelty. The r=0 V word matches known seed99186369905700030000080; this is not an actual196 occurrence.

Set k=2r+2, m=2r+7, L=4r+25. Every odd row is its half, middle and reversed half. U is an even mirror. Repetition notation denotes lists.

| Row | Half | Middle | Width |
|---|---|---|---|
| D | [11,11]++0^m++[11,11,11] | 0 | L |
| E | [5,15]++9^m++[15,5,5] | 10 | L |
| F | [2,17,14]++9^(2r+5)++[4,7,12,12] | 4 | L |
| G | [1,8,17,9,4,4]++9^(2r+2)++[12,3,6,6] | 2 | L |
| U | [10,7,9,9,14,9]++9^(2r+2)++[2,10,5,10] | Even | L-1 |
| V | [9,17,1,8,6,3]++(6,3)^r++[6,12,9,0,5] | 14 | L-2 |

The proposed complete maps V→U→G→F→E→D have carries1,1,0,0,0. Source constructions cover the last three maps. The first two need full normalization proofs.

For growing inward columns, retain low l, high h and previous high digit d. Source z and next high h' satisfy (z+h')/10=h, target=(z+l)%10+d; next low=(z+l)/10 and next delay=(z+h')%10. These describe the existing transition equations, not a new definition.

U→G has the displayed prefix, a9 loop and suffix[2,10,5,10]. For V→U, the prefix reaches d=3-l+h. Each target9 swaps scalar3 with6; a target9 pair admits source loop[6,3]. The final pair[6,12] reaches low1/high0/delay2. Targets2,10,5 use9,0,5, reaching low0/high1/delay6. Centre14 supplies the last target coefficient10. Target2 requires the3-phase, hence even k.

Outstanding: check prior uniform coverage; use an existing full scan/path bridge; prove own widths, admissibility and complete SAME-row maps; compile. Reuse valid_word_realizable if ordinary integer realization is needed. No actual196 conclusion follows from these histories.

# Preliminary earlier history for the zero-four residual branch

Status: hand-derived necessary conditions, not Lean-verified, not accepted, and not an existence claim. These calculations continue the reviewed but uncompiled Terminal40ZeroFourPredecessor source b46f3b8839434027d4fbba4ae7b8325f43a206ea. P196 remains unresolved.

## Starting exact reviewed source statement

Under the original 240-row caps, b in {0,80,160}, and actual phase40 prefix [2,0,4,3,9,f] with f=13 or17, the source gives actual phase39 prefix [10,9,11,11,y,z], with y=4 or9 and z=6 when f=13, z=8 when f=17. Actual H39(3)=1, H39(4)=H39(5)=0. H39(6)=1 when y=4 and0 when y=9.

## Necessary phase38 coordinate possibilities

Write Q38=[6,a,b,r,s,u,...]. The stationary38 equations suggest a in {3,12}, b in {8,17}, r in {3,12}.
- y=4 gives s in {1,10}. For z=6, u in {5,14}; for z=8, u in {7,16}.
- y=9 gives s in {6,15}. For z=6 and s=6, u=0. For z=6 and s=15, u in {0,9}. For z=8, u in {2,11}.
- The u=9 case requires s=15 and actual H38(6)=1.
These coordinate sets are not independent realizations.

## Necessary paired phase38/phase37 first four

| Q38 first4 | Q37 first4 | H37(4) |
| --- | --- | --- |
| [6,3,8,3] | [12,11,3,11] | 1 |
| [6,3,8,12] | [12,11,3,16] | 0 |
| [6,3,17,3] | [12,11,8,1] | 1 |
| [6,3,17,12] | [12,11,8,6] | 0 |
| [6,12,8,3] | [12,15,13,11] | 0 |
| [6,12,8,12] | [12,15,13,15] | 1 |
| [6,12,17,3] | [12,15,18,1] | 0 |
| [6,12,17,12] | [12,15,18,5] | 1 |

## Three proposed moving36 exclusions

The actual phase36 head is13 and its low inlet is0. Target phase37 head12 forces phase36 second8 or17.

1. Phase37 second15 forces phase36 third7 or16. The next moving output is at most17 (not16); thus phase37 third18 is impossible. This removes the last two rows.
2. Phase37 second11 and third8 force phase36 third3 or12 and fourth5 or14. The next moving output is at least4; thus phase37 fourth1 is impossible. This removes row3.
3. Phase37 second11 and third3 force phase36 third3 or12 and fourth0 or9. Fourth0 gives the next moving output at most10. Fourth9 is possible only with third12 and actual H36(4)=1, because the preceding output equals3; its high digit is then0 and the next output is at most9. Therefore phase37 fourth11 or16 is impossible. This removes rows1 and2.

Correction preserved: an earlier informal combination retained fourth36=9 with H36(4)=0. That combination cannot emit third37=3. It is not a valid surviving case and must not be reused.

The proposed surviving first-four pairs are therefore:
A: Q38=[6,3,17,12,...], Q37=[12,11,8,6,...], H37(4)=0.
B: Q38=[6,12,8,3,...], Q37=[12,15,13,11,...], H37(4)=0.
C: Q38=[6,12,8,12,...], Q37=[12,15,13,15,...], H37(4)=1.

## Further preliminary fifth and sixth restrictions

For A, Q37 fifth is0,5,3,7 when Q38 fifth is1,10,6,15 respectively. The moving36 equations give Q36 fifth1 or10. If Q37 fifth=0, then Q36 fifth10, sixth9 and H36(6)=0, so Q37 sixth is at least9.

For B, Q37 fifth is0,4,2,7 when Q38 fifth is1,10,6,15 respectively. Moving36 forces Q36 fifth5 or14 and Q37 fifth at least4. Thus Q38 fifth1 and6 are excluded. The y=4 case requires Q38 fifth10, Q37 fifth4 and H37(5)=1. The y=9 case requires Q38 fifth15, Q37 fifth7 and H37(5)=0. In the latter case the next moving36 output is at least1. For f=13, Q38 sixth0 is consequently excluded, leaving sixth9, Q37 sixth4 and H37(6)=1. For f=17, Q38 sixth2 or11 remain.

For C, Q37 fifth is10,14,12,17 when Q38 fifth is1,10,6,15 respectively, with H37(5)=0,1,1,0. No contradiction is established.

## Remaining formalization obligations

Prove all displayed coordinate inversions using the exact partialEdgeB recurrence and actual suffix carries; derive sufficient width from original caps; implement the three moving36 exclusions without an extra hypothetical realizability assumption; then compose with the actual39/40 source. No coordinate table, upper bound or exclusion in this note may be used as an established theorem until the Lean source is compiled and canonically replayed. The complete reviewed39 theorem remains separate from these calculations.

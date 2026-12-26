# First exit of the modified-R nine state at its incoming center

## Scope

This is a symbolic center classification of the six supplied transition rows in assessment57cc1efa7ef1a131273cff6dfc6540ecae837d01. It does not claim that a local center block extends to an admissible global row or the actual196 orbit. No additional assignment search is used.

Assume the retained modified-R state at i, put v=i+1 and suppose v=A/2. Thus E=A+1 and L=A+2. The ordinary Q ports, its global W-small property, SAME two growths and three nongrowths remain those of the state/step theorem.

## Even incoming width

If A=2v, then L=2v+2. The next low and reflected cuts of every U/T/R row coincide at index v+1.

Each of the six supplied rows has an explicit contradiction:

| Step row | Coincident unequal cuts |
|---|---|
| (4,9,9,9) | Tlow(v+1)=0, Tback(v+1)=1 |
| (4,10,0,1) | Tlow(v+1)=1, Tback(v+1)=0 |
| (4,10,0,2) | Tlow(v+1)=1, Tback(v+1)=0 |
| (4,10,1,4) | Rlow(v+1)=0, Rback(v+1)=1 |
| (5,12,4,9) | Tlow(v+1)=1, Tback(v+1)=0 |
| (9,9,9,9) | Tlow(v+1)=0, Tback(v+1)=1 |

Therefore a first exit at the center can occur only with odd A.

## Odd incoming width

Suppose A=2v+1, so E=2v+2 and L=2v+3.

The U=9 row preserves the modified-R state at v. Its E cuts Elow(v+1)=0 and Eback(v+1)=1 now refer to the same index, so it is impossible.

The U=5 row forces A(v)=9. Since v is the center of the odd-width admissible A row, A(v) must be even, so this row is impossible.

For U=4, the incoming growth balance gives E(v)=14. Its A phase classification has the same three numerical alternatives as the earlier first-four calculation: phase4/A(v)=9, phase5/A(v)=9, or phase5/A(v)=18. The first two contradict A center parity. Hence phase5 and A(v)=18 are necessary.

The E center pair is E(v)=E(v+1)=14. The retained Elow(v)=0 gives Elow(v+1)=1. The exact even-growth center identity therefore yields U(v+1)=10.

The actual carry through that U center forces eta=Uback(v+1)=1. Thus only the three U4/T10 rows remain.

Their next T low is1. The odd U nongrowth center identity gives T(v+1)=0. Its actual carry forces theta=Tback(v+1)=0. Thus only the Q1 and Q2 rows remain.

The odd T nongrowth center identity now gives R(v+1)=2. Its next low is0, so its actual reflected carry gives phi=Rback(v+1)=0. Thus the Q2 row is excluded as well.

The sole surviving supplied center row is

(U(v),T(v),R(v),Q(v),eta,theta,phi)=(4,10,0,1,1,0,0),

with next lows(0,1,0), phase5, A(v)=18 and E(v)=14.

## A compatible local center block

The resulting coefficient block and actual central cuts are consistent with the retained local equations:

| Row | Width | Coefficient at v | Center coefficient or pair | low at v | low at v+1 | reflected at v+1 |
|---|---:|---:|---:|---:|---:|---:|
| A | 2v+1 | 18 | 18 | 0 or1 before further F data | 1 | equals low at v |
| E | 2v+2 | 14 | 14,14 | 0 | 1 | 1 |
| U | 2v+3 | 4 | 10 | 1 | 0 | 1 |
| T | 2v+3 | 10 | 0 | 0 | 1 | 0 |
| R | 2v+3 | 0 | 2 | 1 | 0 | 0 |
| Q | 2v+3 | 1 | 4 | 1 | 0 | 0 |
| S | 2v+4 | 11 | 5,5 | 0 | 1 | 0 |
| Z | 2v+4 | 2 | 11,11 | 1 | 0 | 1 |
| W | 2v+4 | 6 | 3,3 | not needed | not needed | not needed |

The S and Z values use the retained Q ports and actual emission formulas, not an assumed center formula for even-width nongrowth rows. In particular the Z center pair is11, not12: the two S center outputs are6 and5.

The ordinary NineExitCenter lower bound allows exactly this boundary geometry: Q(v)=1 and 2v+3=L. The W values6 and3 do not violate the local all-small requirement. This is a necessary-family/local-compatibility statement only; it is not a global witness.

## Further SAME F data

If the retained earlier incoming row F has width A-1=2v and grows to A, A(v)=18 makes the two central F outputs9. The actual paired-center carry recurrence leaves:

- F center pair9 with central low0 and the preceding low0; or
- F center pair18 with central low1.

The apparent numerical option F center8 with low1 is impossible: the preceding equal center coefficient8 cannot generate that carry.

Using the SAME F→A growth equation one column left and its actual low/reflected recurrences further forces A(v-1)=14, eliminating the A(v-1)=5 alias. The remaining F profiles are:

| F central pair | F(v-2) | F low at v-1 | F low at v |
|---|---:|---:|---:|
| 9 | 5 | 0 | 0 |
| 18 | 5 | 0 | 1 |
| 18 | 14 | 1 | 1 |

This sharper F projection is prospective and has not been formalized or independently reviewed. It does not itself exclude the center family.

## Consequence for the next proof obligation

The modified-R state itself cannot reach the incoming center, but a first U4 exit can meet the odd center in the precise Q1 family above. Therefore an unconditional strict bound for every later exit is not supported by these local equations. A finite-run theorem should retain this terminal family, the early U4/U5 exits, every Q-port profile and the SAME incoming rows.

# SAME forward fifth coefficient at least17

Status: complete Lean source checkpoint, independent review 和 native compilation pending. The source does not select an actual196 history or alter any finite cover.

## Exact interface

Module `P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineForwardSeventeenBound` exports `nine_step_nine_nine_sixth_one_fifth_ge_seventeen`.

The complete original eleven-argument block is retained byte-for-byte: s, L, admissibility, the initial lower width bound3, the exact nine-edge clock010100100, the seven SAME-row head pairs, the original third-support disjunction, the terminal-row low premise, initial fourth9, initial fifth9, 和 row6 fourth9. The conclusion is

`s 5 = 1 → 17 ≤ (iterPairs s L 6).2 4.`

The initial-sixth equality is conclusion-side input, supplied separately by the incoming exact-one theorem. No new width, carry, or clock premise is introduced. The terminal binder retains its original intended-unused name.

## Shared row definitions

For each actual iterPairs row k, set Xk=row[k][3], Yk=row[k][4], Zk=row[k][5]. Define Bk, Ck, Ek as the actual cuts at width(k)−4, width(k)−5, width(k)−6. Every interval below uses these same rows 和 cuts.

The unchanged alignment/fifth argument supplies X1=X2=X3=18, X4=16, X5=14 和 B0=0. Its unchanged fifth recurrence gives

`Y1=Y2=18,`
`Y3=Y4=17+C2,`
`Y5=15+2*C2+C4,`
`Y6=11+4*C2+2*C4+C5.`

The generic sixth-column equations are also unchanged. Their cut equation is (Zk+Ek)/10=Ck; the two emissions use the actual low carry at column4 和 the actual clock bit.

## New scalar interval chain

| Actual row | Derived sixth interval | Its actual upper-sixth cut |
| --- | --- | --- |
| 1 | 2≤Z1≤3 | C1=0 |
| 2 | 11≤Z2≤12 | C2=1 |
| 3 | 3≤Z3≤6 | C3=0 |
| 4 | 12≤Z4≤15 | C4=1 |

At row0, Z0=1 和 the actual low-five carry0 yield Z1=1%10+(1+E0)%10. Since E0≤1, Z1 lies in [2,3]. Thus (Z1+E1)/10=0, giving C1=0.

The row1 growing edge has Y1=18, low-five carry1, 和 C1=0. Hence Z2=(Z1+1)%10+8 lies in [11,12]. Its actual cut (Z2+E2)/10 equals1, so C2=1.

The row2 nongrowing edge has low-five carry1. Both z+1 和 z+e have quotient1 for 11≤z≤12 和 e≤1. Their exact mod/div equations give Z3=(Z2+1)%10+(Z2+E2)%10 in [3,6]. Consequently C3=0.

Now Y3=17+C2=18. The row3 growing edge again has low-five carry1, giving Z4=(Z3+1)%10+8 in [12,15]. Its actual cut gives C4=1.

Substituting these same C2 和 C4 into the unchanged fifth formula yields Y6=17+C5. Natural-number nonnegativity proves Y6≥17. No independently chosen C2/C4 witness is used.

## Width boundary

The unchanged accepted fifth-history API proves width(k)≥6 for every row used. Therefore column5 fits. At exact width6, Ek is the real carry at0; the proof never replaces it with an independent bit or invokes an unfitted interior formula. No width7 hypothesis is added.

## Reuse 和 verification

All sixteen original private alignment/fifth helpers are byte-identical to the reviewed forward14 source. The complete 5,890-byte public SAME-row formula prefix is also identical. Six new small scalar helpers replace the old four endpoint-specific helpers. Each new scalar helper has at most three Nat variables; the public proof has no omega call.

The source remains separate from the immutable forward14 pair8966. REUSE_AND_DELTA_RECORD.json gives nine exact source substitutions 和 five audit substitutions with full forward/inverse reconstruction. The expanded audit repeats the complete type 和 all eleven arguments. Twenty-four author static checks pass; no native proof, old proof replay, payload access, or enumeration occurred. Root owns independent review 和 finite/canonical composition.

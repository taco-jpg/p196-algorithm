# Original16 eleven-five-twelve tail cut

Status: complete Lean source; independent source review, compilation, kernel replay and endpoint axiom audit pending. This is an original-cap local exclusion, not a whole A1 or P196 conclusion.

## Public scope

For the original cap witness and b in {0,80,160}, assume only actual16.take6=[17,11,5,10,12,u] and u in {3,12}. The endpoint concludes False. The six-entry original prefix establishes width>=6 internally.

Write Qt for rows.getD(b+t)[], at(i) for Qt.getD i 0, and Ht(k) for the actual highCarry(b+t,Qt,k). All depths use the same actual rows and their actual carry inlets; no independent cropped carry is selected.

## Actual15 depths4,5,6

The clock0 stationary actual15 edge at depth4 has target [17,11,5,10]. The complete copied inverse fixes actual15.take4=[8,15,12,4] and H15(4)=1.

The actual recurrence gives H15(4)=(a15(4)+H15(5))/10. At depth5 the next low inlet is0, so the target fifth12 gives a15(4)%10+(a15(4)+H15(5))%10=12. The quotient1 condition and original digit/carry bounds force a15(4)=16 and H15(5)=0. The coefficient9 boundary is explicitly split before this reduction.

At depth6 the low inlet is1. Actual H15(5)=0 gives (a15(5)+H15(6))/10=0. The target sixth satisfies (a15(5)+1)%10+(a15(5)+H15(6))%10=u. Keeping the coefficient9 wrap until the equation excludes it gives exactly:
- u=3, a15(5)=1, H15(6)=0;
- u=12, a15(5)=5, H15(6)=1.

## Actual14 depths5,6

The reviewed public original14 lower bound supplies 8<=a14(1) from the original cap witness alone. The actual14 clock1 stationary edge at depth5 targets [8,15,12,4,16].

Its second output15 permits a14(1)=7 or16. The public lower bound removes7. Its third output12 gives a14(2)=5 or14. Its fourth output4 removes5 and forces a14(2)=14, a14(3)=9 and (a14(4)+H14(5))/10=0. The actual recurrence records H14(4)=0. The fifth output16 then gives (a14(4)+1)%10+9=16, hence a14(4)=6.

Thus actual14.take5=[17,16,14,9,6]. At depth6, lowCarry14(5)=0 follows by direct reduction of this exact prefix. The sixth target coefficient is the same a15(5) already restricted above:
a15(5)=a14(5)%10+(6+(a14(5)+H14(6))/10)%10.
The actual bounds make the high quotient0 or1, so the second summand is6 or7. Therefore a15(5)>=6, contradicting both1 and5.

## Source and dependency discipline

There are14 complete declarations:9 exact private copies,4 new isolated arithmetic lemmas and1 new full original-row adapter. Six copies originate in the reviewed phase16 eleven-fourteen-twelve source; three originate in the preserved root scalar file. Only the public phase14 lower-bound theorem is a new research import; the other three direct imports are existing accepted foundations. That lower-bound source remains native-pending.

No full stationary-nine or moving-nine theorem is used. No native process, finite census, source parser, fixture suite, archive read, object-key recomputation, cache/ledger write or ref action was performed for this packet.

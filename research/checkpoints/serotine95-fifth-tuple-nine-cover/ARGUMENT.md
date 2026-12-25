# Q9 necessary fifth-tuple cover

Status: complete arithmetic Lean source; independent review 和 native verification pending. Physical composition is a separate unfinished obligation. This checkpoint does not claim P196 or original196 membership.

## SAME variables

Write X_k for the fourth folded column, Y_k for the fifth folded column, B_k for carry at W_k-4, C_k for carry at W_k-5. Every occurrence at time k belongs to the same actual row. The physical API gives B_k=(Y_k+C_k)/10. The non-growth fifth update is (Y_k+low4_k)%10+(Y_k+C_k)%10; the growth update is (Y_k+low4_k)%10+(X_k+B_k)%10. Bounds are 0<=Y_k<=18 和 0<=B_k,C_k<=1.

The accepted ThirdAlignment API gives the actual third sequence 9,18,17,16,14,9,9. Accepted SixSupport supplies the possible initial fourth values 2,4,6,8,9. This new raw source imports only the accepted Foundation. The existing physical templates supply the following fourth traces; their relevant private trace bodies may be reused in a new physical producer, with native-pending status preserved.

| Initial X0 | X1 | X2 | X3 | X4 | X5 | X6 | B0 | B2 | B4 | B5 |
|---|---|---|---|---|---|---|---|---|---|---|---|
|2|4|13|7|14|9|9|0|0|0|1|
|6|13|13|7|14|9|9|1|0|0|1|
|4|8|17|16|14|9|9|0|1|0|1|
|8|17|17|16|14|9|9|1|1|0|1|
|9|18|18|18|16|14|9|0|1|1|1|

## Future support

At row6 the first four columns are 11,9,9,9. Growth produces row7 first four columns 2,1+B6,9-9B6,9-9B6. Actual admissibility gives B6<=1.

If B6=0, row7 is 2199. B7=0 would make row8 begin 4,2,18,18; its next third is17, contradicting the entire small terminal row. Therefore B7=1, row8 is4399, 和 terminal fourth<=9 forces B8=1. Both low fourth carries at rows7 和8 equal0.

If B6=1, row7 is2200. Non-growth gives row8 first four columns 4,4,0,B7, so both low fourth carries again equal0. No arbitrary independent carry is introduced.

Consequently, with u=Y6,v=Y7,w=Y8,z=Y9:

v=(u+1)%10+(9+(u+C6)/10)%10,
w=v%10+(v+C7)%10,
z=w%10+(w+C8)%10,
z<=9,

和 (u+C6)/10=0 implies (w+C8)/10=1.

If u<=3, v=u+10 和 w<=7, contradicting the last implication. If u is8,12,17, then v is18,3,8 respectively; two non-growth steps from any of3,8,13,18 give z>=12. This leaves exactly the necessary twelve-value set {4,5,6,7,9,10,11,13,14,15,16,18}. The public future_fifth_support theorem proves this arithmetic implication. Derivation of its physical cut implication remains explicit work, not an extra final premise.

## Low tail shared by initial2/6 和4/8

Let v=Y4,w=Y5,u=Y6. The relevant cuts are (v+C4)/10=0 和 (w+C5)/10=1. For v>=6, the two non-growth equations plus future support give:

v=6 -> u in{6,7,9};
v=7 -> u in{10,11,13};
v=8 -> u in{14,15,16};
v=9 -> u=9.

This is a direct quotient-window argument. It does not read any saved candidate table.

### Initial2/6

Row2 has cut0 和 row3 has low4=0. The row3 growth equation is Y4=Y3%10+7+(Y3+C3)/10. Y4<=9 restricts Y3 to0,1,2,10,11. The preceding non-growth equation, Y2>=3 和 the row2 cut remove0,1,2, leaving:

Y2=4 -> Y3=10 -> Y4=8 -> Y6 in{14,15,16};
Y2=5 -> Y3=11 -> Y4=9 -> Y6=9.

The first growth equation then recovers initial fifth values. Initial2 gives Y0=0 for Y2=4, 和 Y0=0 or5 for Y2=5. Initial6 gives Y0=9,10,14 for Y2=4, 和 Y0=10 or15 for Y2=5. The boundary Y0=9,C0=1 is retained, rather than using truncated subtraction as an identity.

### Initial4/8

Row2 has cut1 和 row3 low4=1. The growth equation Y4=(Y3+1)%10+6+(Y3+C3)/10, together with Y4<=9, gives:

Y2=9 -> Y4=7;
Y2=10 -> Y4=8 or9;
Y2=14 -> Y4=6,7,8;
Y2=15 -> Y4=9.

The initial4 growth inverse gives initial fifth pairs respectively {0,5},{1,5},{3,7},{3,8}. Initial8 gives {10,15},{11,15},{13,17},{13,18}. Combining the correlated Y2/Y4 cases with the low-tail table produces the six explicit initial-fifth groups in each public conclusion.

## High tail for initial9

Both later cuts equal1 和 both low fourth carries equal1. Quotient windows yield Y5+19=2Y4+C4 和 Y6+19=2Y5+C5. Future support forces Y4>=15, giving:

Y4=15 -> Y6 in{4,5,6};
Y4=16 -> Y6 in{7,9,10};
Y4=17 -> Y6 in{11,13,14};
Y4=18 -> Y6 in{15,16,18}.

The preceding growth equation Y4=(Y3+1)%10+8+(Y3+C3)/10 implies Y3 in{6,7,8,15,16,17,18}. The SAME row2 cut1 和 non-growth equation then give:

Y2=12 -> Y4=15;
Y2=13 -> Y4=16 or17;
Y2=17 -> Y4=15 or16;
Y2=18 -> Y4=17 or18.

The initial fifth inverse gives Y0 in{1,6},{2,6},{4,8},{9}, respectively. Correlation is retained at both joins. Independent marginal supports would be insufficient.

## Verification 和 data status

There are six complete public Lean endpoints 和37 private helpers. Every private arithmetic helper has at most five Nat parameters; every public proof body contains zero omega calls. Each public full type is repeated verbatim as an imported example in ImportedAudit.lean.txt. No sorry, admit, custom axiom, native_decide, generated inverse table or data-membership premise appears.

Only the already saved154 records were indexed:118 have row6 fourth9,36 of those were removed by the saved sixth extension,82 survived. The 24 literal conclusion groups were compared to those118 records 和 match exactly. That consistency check is not a Lean proof or an existence claim. No original generator, reverse-add search or transition evaluator was rerun.

The raw module remains uncompiled. Potential Lean/performance issues must be resolved by the owned strict native gate later. No source/type weakening is authorized by this checkpoint.

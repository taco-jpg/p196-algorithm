# Residual nongrowing group3: uniform column7 restriction

Status: SOURCE_ONLY_UNCOMPILED_AUTHOR_DATA_NOT_PEER. Native execution and admission remain separate.

## Exact domain

Admissible X has width P; admissible W/V/S have width Q=P+1; 7<P. X→W grows; W→V→S→M are nongrowing. The six-column prefixes are W=[1,6,8,5,6,14], V=[2,12,16,10,13,8], S=[5,5,14,2,7,17]; M5=15, X4=4, X5=9. The actual24 wrapper derives these from the SAME X/W/V/S/M records in parent 9be14b5663f834663354b3457aafb26716f09d68. It retains the entire parent, all19 paired prefixes, both F5 alternatives, all old guards, and unassigned global M-back6.

## Analytic argument

Let a_Z(i)=carry Z i and b_Z(i)=backCarry Z width i. These are actual Foundation carries, all at most1.

For nongrowing Z→Y:
Y_i+10(a_Z(i+1)+b_Z(i))=2Z_i+a_Z(i)+b_Z(i+1).
Low/back bounds are
10a_Z(i+1)≤Z_i+a_Z(i)≤10a_Z(i+1)+9
and
10b_Z(i)≤Z_i+b_Z(i+1)≤10b_Z(i)+9.

Known column5 values force cut6 W=(1,0), V=(0,0), S=(1,1). X4=4, X5=9, W5=14 force X-low6=0, X-back5=X-back6=1, backOutput X5=0. Consequently W6=X6 mod10 and X6≥9.

Column6 implies W6∈{1,2,3,4,9}, X6∈{9,11,12,13,14}. The omitted provisional W6=1 arm is necessary: X/W/V/S/M at6=11/1/4/9/0 satisfies all local constraints. The incomplete preliminary set is not used.

M6=9 forces X/W/V/S at6=13/3/7/14, W/V low7=0/0, W/V/S back7=0/0/0. The next nongrowing balances imply W7≤2, whereas growing X→W gives W7≥3 from backOutput X6=3+backX7. Thus M6≠9 at every permitted width.

M6=0 forces cut7 W=(0,1), V=(0,1), S=(1,1), X6=11. The growing edge gives W7≤11; the nongrowing balances force W7=V7=S7=9, M7=0. Also X7=7+9backX7, lowX8=backX7, low8(W,V,S)=(0,0,1), back8(W,V,S)=(1,1,1). This conditional frame is retained, not excluded.

X6=14 forces W6=4,V6=9,S6=18. Nongrowing W/V bounds give W7≤4; the growing edge gives W7≥4+backX7. Thus W7=4, backX7=0, X7=9, backX8=0. Exactly:
V7=8+backW8;
S7=16+2backW8+backV8;
M7=13+4backW8+2backV8+backS8.
Admissibility gives backW8+backV8≤1. Since S7≥16, backS7=1, hence M6=18. Therefore13≤M7≤18.

All literal6→7/7→8 index specializations are normalized by explicit change statements before omega. No census table is consumed by Lean.

## Supplemental data / limitations

The published self-contained COLUMN67_ANALYSIS.js checks only these prescribed local columns:40 column6 states and688 column7 states, with34 distinct column6 states extending. Four next-column states retain M6=0; six retain X6=14. These local states are not claimed to be complete admissible words or actual196 histories. No inverse graph is expanded, no whole group is eliminated, and no Y-graph data is used.

Root's L=18 center argument, Direct's guarded forward M6 necessity, and Support's growing parity remain separate. No result here assumes them. All3 copied emission helpers come from reviewed generic e8ce32de39cc2be83fc6b2aee7b1b8cb44fce645. Exact Foundation is8a865176625283648a8a20dd2411ed77670eb0a2. Parent289+14 review2519e0d7 is reused without repeating its proof review. New modules and pending parent dependencies require independent source review and native admission; fixed15/full18 is unchanged.

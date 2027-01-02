# Fixed-width backward-determined strict-GF head seam

2027-01-02. Extension to the [specified-prefix two-column seam](README.md), with a different restriction: a 3-column total exterior (head plus two arbitrary columns), but NO imposed temporal waveform for the other two columns. We only fix the genuine strict GF head 17→8→17 and attach the independently supplied B/C/E/H raw periodic body immediately at ordinary column3. All temporal periods are covered for this particular collar width.

Head q0=17 forces G, gives low outgoing carry1, r0=8, and high emitted digit 7+h1 where h1 is the free binary high carry from column1 into column0. The subsequent F has high OUT0 and must recover q0=17, forcing the incoming high carry from column1 equal1; F low outgoing carry at head is0.

Take q1∈0..18 and three free binary inward carry choices h1,h2,v2 (h1,h2 the actual high OUT from columns1,2 in G and v2 the actual high OUT from column2 in F). The local first-column equations are exactly

    B1=q1+h2−10h1, r1=(q1+1) mod10+7+h1,
    C1=r1+v2−10, l2=floor((q1+1)/10), lf2=floor(r1/10),
    q1'=r1 mod10+C1.

Require both B1,C1 to be ordinary digits. At body phase t and spatial offset j, the body fixes the true local incoming G and F cuts (L,H,Z) and (LF,HF), where Z is the preceding high G emission. Hence the second exterior column is forced backwards:

    q2=Z−H+10h2.

Require q2 in 0..18 and floor((q2+l2)/10)=L. Then

    r2=(q2+l2) mod10+B1,
    C2=r2+HF−10v2,
    q2'=(r2+lf2) mod10+C2.

Require ordinary digit C2 and floor((r2+lf2)/10)=LF. These produce the full physical one-epoch joint exterior transition (q1,q2)→(q1',q2'). All possible q2 are already accounted for by the forced formula; no extra column or cap width is tried.

Enumerating just this exact local relation yields, for j0..3:

|body spatial offset|physical phase edge counts 0,1,2,3|phase0→1 compatibility|
|---|---|---|
|0|8,15,8,4|0|
|1|1,3,8,11|0|
|2|8,12,13,9|0|
|3|0,2,8,6|0|

At every offset, no phase0 edge can connect to any phase1 edge on the entire pair (q1,q2). This is independent of the initial epoch rotation: every repeated body must pass both phases in succession. Thus no head-17 actual strict-GF exterior having exactly three ordinary columns can attach to this exact periodic body, even if its first/second inner column temporal periods are arbitrary. This is a fixed-width exact obstruction, not the arbitrary-depth T16 question.

`StrictGFBodyHeadInverseSeam.lean` imports the previous finite arithmetic source and states the finite adjacency theorem and no-two-edge result. Strict Lean 4.19 / official checker pending unless a later exact replay receipt is supplied. The full physical adapter is above; the independent JS checks the precise finite head relation without taking any real trajectory or scanning any other width. No all-time witness.

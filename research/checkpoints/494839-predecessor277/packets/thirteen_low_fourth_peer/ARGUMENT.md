# Exact phase21 thirteen / low-cut review

Subjects: Algebra 0b0e4926c5ce8ccc316747193cb25d084cd2d8e4; Actual 0d868a394a23f351289c9af1ae60d29aac849296.

## Scalar derivation

Write v for the actual phase21 fourth coefficient. The four independent bits a,b,c,d are the actual phase21,22,23,24 cut4 carries. Put s=Q22[3], t=Q23[3], u=Q24[3], r=Q25[2]. The displayed steps, under (v+a)/10=0, give
s=(v+1)%10+(v+a)%10,
t=s%10+6+(s+b)/10,
u=t%10+(t+c)%10,
r=(u+1)%10+8+(u+d)/10.
The complete rows are [18,11,6,s], [16,11,8,t], [14,3,18,u], [8,12,r].
The remaining scalar gates are (t+c)/10=1 和 r in {10,11,14,15,16}.

The first gate implies v<=9, with a=0 when v=9. For v<=8, s=2*v+1+a; for v=9, s=9.

| Profile arm | Admissible (v,a), with extra b condition | s | t | c | u | r |
|---|---|---|---|---|---|---|
| 1 | (1,1), (6,0) | 4,13 | 10 | 1 | 1 | 10 |
| 2 | (2,0), (6,1) | 5,14 | 11 | 0 | 2 | 11 |
| 3 | (2,1), (7,0) | 6,15 | 12 | 1 | 5 | 14 |
| 4 | (3,0), (7,1) | 7,16 | 13 | free | 6+c | 15+c |
| 5 | (4,0,b=0), (9,0,b=0), (8,1) | 9,9,18 | 15 | free | 10+c | 10+c |

These are exactly the eleven FourthCover pairs. The two occurrences of s=9 require b=0. The s=18 arm leaves b free.

For completeness, t<=8 fails (t+c)/10=1. At t=9 the only possible c=1 gives u=9, r=8 or9. The discarded choices (t,c)=(10,0),(11,1),(12,0) give r=9,12,13. At t=14, c=0 gives r=17 while c=1 gives r=8 or9. At t=16, r=12+c. Thus none satisfies the five-value gate.

On every retained arm u lies in {1,2,5,6,7,10,11}; changing d between 0 和 1 does not change (u+d)/10. The new phase24 cut4 bit therefore stays free.

## Actual supplier alignment

The exact accepted phase21 triple profile binds all carries to the same original capsB rows. Its phase22 prefix is [18,11,2*(r%10)+a]. Substituting actual r=13 和 actual phase21 cut3=0 gives [18,11,6].

An independent short forward-prefix step at phase22 gives [16,11,8] for either omitted-suffix bit. Comparing this exact same-row prefix with the three accepted phase23 triple arms excludes third4 和 third9; the third8 arm has actual phase23 cut3=1. This middle arm contains no phase24 cut3 restriction.

The four longer forward-prefix calls bind a,b,c,d separately to actual cut4 at phases21..24. The short phase22 omitted bit is not identified with b. The recurrence at phase23 index3 uses c, so it supplies precisely (t+c)/10=1. The recurrence at phase21 index3 uses a 和 the explicit cut21 premise.

The accepted phase25 third-cover theorem supplies the five-value gate on the same actual Q25 row. Its separate Entry theorem retains actual phase25 cut3, phase29 second coefficient 和 phase29 cut2. No arbitrary row, shortened trajectory, or periodic-row assumption is introduced.

The low11 caller obtains width>=6 from the accepted original-caps boundary theorem, then uses the accepted ForcedFuture q21 和 cut21 fields. It introduces no new width hypothesis.

## Scope and history

The predecessor Algebra 5bf8cefb605524a9563595bab0ca2f7df3e832d7 is retained. The only current source change is the scoped synthInstance.maxSize=4096 plus noncomputable qualifier on the constructive Profile instance. The Profile formula, Gate, every public declaration type 和 six current audit selectors remain exact. Root reports the predecessor rejected at Decidable synthesis with no object, then current Algebra accepted. Native outcomes are separate from this semantic review.

This peer executes no compiler, diagnostic, graph, or finite search. It adds no approval gate. Review conclusion: no source, correlation, actual-carry, or caller-strengthening defect found.

# TenOneNine ancestry exclusion — complete source, native pending

Source: 902d9ede8a4d3b3ddaf127344de03d0207cd25b4
Module: P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion
Sole import: P196.Foundations.LychrelDigitSums
Single audit: ten_one_nine_zero_has_no_seven_predecessors
Source status: complete uncompiled Lean. No native compiler, replay, workflow, payload download or ref mutation was performed.

## Exact public scope

Eight supplied rows q 0 through q 7 have seven complete finite nextColumns joins and seven actual nextWidth equalities. Only q 0 is assumed admissible, with width at least 4. The existing NormalizationBridge.admissible_next and admissible_congr theorems propagate admissibility; nextWidth is either L or L+1, so every width remains at least 4. The final prefix is 10,1,9,0. The conclusion is False.

The theorem covers both clocks on every edge. It does not assume a clock sequence, actual196 occurrence, palindrome, low final row, first-hit minimality, or an unproved predecessor existence. Seven edges are the proved bound. The preliminary five-edge suggestion is not used.

## Actual physical frame

For one actual admissible source a of width L, let A,B,C,D be a 0,a 1,a 2,a 3; l_i=carry a i and r_i=carry a (L-i). The terminal clock is carry a L. Every low/high cut in the source is literal; no independent free inlet is introduced.

For each of the four source columns, the exact quotient equations are converted to the equivalent linear intervals:
10*u <= x+l <= 10*u+9 and 10*h <= x+z <= 10*h+9.
The source coefficients are at most18, the actual carries are at most1, and A is positive.

Nongrowth emissions:
Y0+10*l1 = 2*A+r1;
Y1+10*(l2+r1) = 2*B+l1+r2;
Y2+10*(l3+r2) = 2*C+l2+r3;
Y3+10*(l4+r3) = 2*D+l3+r4.

Growth emissions:
Y0+10*l1 = A+1;
Y1+10*(l2+1) = B+A+l1+r1;
Y2+10*(l3+r1) = C+B+l2+r2;
Y3+10*(l4+r2) = D+C+l3+r3.

The growth outgoing reflected cut at column i is L-(i-1), not L-i. It is normalized directly from the public next_column_overflow_interior equation. At L=4 the cut L-4 remains the actual carry at0; the proof does not substitute an arbitrary endpoint bit.

## Necessary prefix classes

The private classes record successive necessary predecessor heads. They are implications only; no converse or full realizability is claimed.

R0: [10,1,9,0].
R1: [5,0,9,10] or [5,0,14,9].
R2: [2,10,4,5], [2,10,9,4], [2,10,6,9], or [2,10,6,14].
R3: [1,5,2,2], [1,5,3,4], [1,5,3,7], [1,5,4,12],
    or every one of [11,{8,17},{1,10},{3,12}].
R4: outer5, with either second14 and third0, or second14/third4/fourth11or16, or second18.
R5: [2,17,1,15] or [2,17,1,18].
R6: [1,8,10,17] or [1,8,10,18].

Fourteen scalar lemmas prove NG and G implications R0->R1 through R5->R6, then impossibility from R6. Their inputs are only the four shared-cell linear intervals and four exact emission equations. No finite table, scan, state census or graph computation is used.

R4 deliberately forgets irrelevant fourth coefficients in branches already excluded by the shorter prefixes5,14,0 and5,18. This is a harmless necessary superset, not an omitted surviving branch.

## Branch corrections retained

The growth predecessor of [2,10,9,4] has all eight combinations [11,{8,17},{1,10},{3,12}]. All eight are retained. The proof does not assume the initially suggested unique11171012 head.

For a growth source emitting [1,8,10,*], the source begins10,{7,16},{3,12}. Its right delay at the fourth target position is at most4, so the target fourth coefficient is at most13. The weaker safe bound13 suffices to exclude17 and18; an unjustified bound12 is not used.

## Composition

lift_transfer derives the actual terminal clock cases0/1 from carry_bounded, obtains the corresponding actual frame, and rewrites only the four finite target coefficients through the supplied nextColumns equality. history_state separately transports full admissibility and the width lower bound through all seven supplied edges.

The final public proof applies the seven necessary implications to the same row family q and width family L in reverse order. It never identifies unrelated existential witnesses, changes a source row, or discards a growth branch.

## Exact source checkpoints and boundaries

92e2507e00cf281de09a243b2cba6dd19672c181: first physical-cell partial, provisional namespace.
3f2abd594d01365793d40f4f017513e31ef0d1f1: actual window partial with final namespace.
452533e59485d503e33098a8b18cc6445e457e21: complete physical frame extraction.
a04c577b6d405a5121c5aa8158b96864ac99fee3: physical frames, seven classes, all fourteen scalar implications.
902d9ede8a4d3b3ddaf127344de03d0207cd25b4: complete source adding only physical transfer, history transport, public theorem and single audit to the final scalar checkpoint.

The complete source starts with the exact a04c scalar body before its namespace end. Foundation source authority inspected:8a865176625283648a8a20dd2411ed77670eb0a2. This is source/API author analysis, not compiler acceptance.

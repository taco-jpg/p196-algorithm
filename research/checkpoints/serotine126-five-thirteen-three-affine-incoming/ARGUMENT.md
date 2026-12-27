# FiveThirteenThree affine incoming profile

## Status 和 exact scope

This is a source-only necessary incoming profile. The paired source 和 complete imported audit are at 0f53c4aebb67813a0242a8ce08326e6b6a4b5697. Native compilation, official replay, 和 full imported-audit execution have not been performed for this new module. A genuine independent source/API review is requested.

The supplied current row is the exact canonical digit representation of orbit196 at positive time k. Its width caller is W at least4, the parameters b 和 c are binary, 和 its column-sum prefix is

\[
[5,\;13+4b,\;3+10b+5c].
\]

The theorem has thirteen callers, with no fourth-column premise, no earlier history, no First228 premise, 和 no Global obstruction. It imports Foundation only. The older ElevenSixEight result is an upstream motivation, not an imported or applied theorem in this packet.

R95 supplied the preliminary target, mode alternatives, 和 width-overlap suggestions. R126 checked the quotient correlations 和 authored the four new scalar implications, two local mode profiles, actual-history application, 和 complete audit. Eleven older private declarations are copied literally from the accepted FiveNineNine source. Their historical authorship 和 acceptance are recorded separately.

## The SAME actual predecessor

Current width4 is impossible by reflection: the second 和 third column sums would be equal, requiring \(6b+5c=10\). The four binary assignments give \(0,5,6,11\), so none satisfies the equality. Thus W is at least5.

The copied actual_predecessor helper is applied once to the supplied current canonical witness. It returns r at time k-1 和 a width L, together with:

- the exact canonical representation of orbit196(k-1);
- admissibility of its column sums;
- nextWidth equal to the supplied W;
- the equality of every emitted column with the supplied current column sum.

No branch replaces r with a different predecessor. The helper initially gives L at least4. The mode-specific reflection checks strengthen this to L at least5 in the public conclusion.

## Nongrowing mode

For a nongrowing cell, the copied NgCell relation is

\[
x\le18,\quad l,h\le1,\quad
l=\lfloor(x+\ell)/10\rfloor,\quad
H=\lfloor(x+h)/10\rfloor,\quad
y+10(l+H)=2x+\ell+h.
\]

Here \(\ell,H\) are the incoming lower 和 reflected cuts, 和 \(l,h\) are their next cuts.

The accepted head-five cell gives old first column2, lower carry1 equal0, 和 reflected carry1 equal1. The new second-cell implication

\[
\operatorname{NgCell}(x,0,1,13+4b,l,h)
\]

gives \(x=16+2b\) 和 \(l=h=1\).

The new generic third-cell identity is

\[
\operatorname{NgCell}(x,1,1,y,l,h)
\Longrightarrow
x=9+\lfloor(y+1)/2\rfloor,\quad l=1,\quad h=(y+1)\bmod2.
\]

The backward quotient first forces x at least9; the forward quotient then forces l=1. The emission equality becomes \(y+20=2x+1+h\), which gives the stated quotient 和 remainder. The x=9, y=0, h=1 wrap is retained in the generic lemma. No blanket removal of that corner is used.

Substituting \(y=3+10b+5c\) 和 the binary c yields the exact SAME nongrowing predecessor:

\[
[2,\;16+2b,\;11+5b+2c],
\]
with lower cuts \([0,0,1,1]\) 和 reflected cuts \([0,1,1,c]\). Nongrowth gives L=W.

If L=5, the reflected depth3 index L-3 is lower depth2. The typed identity between those cuts gives c=1. The canonical central column is then \(13+5b\), which must be even; the binary b therefore equals1. If L=6, reflected depth3 和 lower depth3 coincide, so c=1. These constraints are retained as implications, 和 the width5 arm is not discarded by this positive-time interface.

## Growing mode 和 quotient correlations

The accepted growing-head helper gives old first column14 和 lower carry1 equal1. The first reflected cut remains a binary u; it is not set to zero.

The accepted second-output bound gives at most14. Since the supplied second output is \(13+4b\), growth forces b=0. The new exact second-cell implication then gives

\[
p_1=8+9u,\qquad \text{lower carry2}=u.
\]

Write v for reflected carry2, t for reflected carry3, 和 l for lower carry3. The complete third-cell equations are

\[
l=\lfloor(p_2+u)/10\rfloor,\qquad
v=\lfloor(p_2+t)/10\rfloor,
\]
\[
(p_2+u)\bmod10+(8+9u+v)\bmod10=3+5c.
\]

For binary u 和 v, the delayed terms are respectively 8,9,7,8. The third output is therefore at least7, forcing c=1 和 target output8. The backward quotient is retained in every arm:

| u | v | Consequence |
|---|---|---|
| 0 | 0 | The residue is0. The backward quotient excludes the value10, so \(p_2=0,l=0\); t remains binary. |
| 0 | 1 | The delayed contribution9 already exceeds target8, so this arm is impossible. |
| 1 | 0 | The residue is1. The backward quotient excludes the value10, so \(p_2=0,l=0\); t remains binary. |
| 1 | 1 | The residue is0 after adding1, so \(p_2=9,l=1\). The backward quotient forces t=1. |

Consequently growth selects b=0,c=1 和 exactly the following necessary alternatives:

| Predecessor prefix | Lower cuts | Reflected cuts | Width conditions |
|---|---|---|---|
| [14,8,0] | [0,1,0,0] | [1,0,0,t] | L at least5; L=5 forces t=0; L=6 forces t=0 |
| [14,17,0] | [0,1,1,0] | [1,1,0,t] | L at least5; L=5 forces t=1; L=6 forces t=0 |
| [14,17,9] | [0,1,1,1] | [1,1,1,1] | L at least6 |

Each growing arm also retains L+1=W 和 the same full canonical/admissible/column join.

At L=4, reflection would equate the second 和 third predecessor columns. None of 8=0, 17=0, or 17=9 is possible, proving L at least5. At L=5, reflected depth3 is lower depth2, which supplies the distinct t=0 和 t=1 conditions in the first two arms. The third arm has odd central column9 和 is excluded at L=5. At L=6, reflected depth3 is lower depth3, giving t=0 in the first two arms 和 the already retained value1 in the third.

## Verification 和 reuse boundaries

The author checker passes 94 static source/API/provenance checks. It verifies the full raw source/audit type equality, all thirteen callers, balanced delimiters, exact eleven donor bodies, the complete source assembly, the saved donor acceptance, the SAME history fields, 和 all four mode alternatives. It does not claim Lean parsing or kernel acceptance.

Four diagnostics were executed once, only for newly authored scalar implications:

| New scalar | Assignments | Satisfying antecedents | Failures |
|---|---:|---:|---:|
| ng_zero_one_thirteen_seventeen | 152 | 2 | 0 |
| ng_one_one | 1444 | 19 | 0 |
| growing_five_thirteen_second | 152 | 4 | 0 |
| growing_five_thirteen_third | 608 | 5 | 0 |

These finite checks are supplemental diagnostics, not replacements for the supplied Lean proofs. The static reproducer authenticates their saved records without executing them again. No accepted proof or older scalar census was replayed.

The exact donor source hash matches the saved 6cf124d4 acceptance record for original run51978201218. That record retains three PASS stages for the donor. Only its saved text 和 source were read; no original endpoint or binary was acquired.

The bounded occupancy evidence includes all196 inspected Issue505 comments 和 the exact default-branch search results. It distinguishes the upstream ElevenSixEight output 和 the different older fourth-predecessor family from the present standalone interface. It does not claim global novelty.

A separately proposed stronger-clock width5 closure for the actual [2,18,18] predecessor is not part of this immutable full1 type. Any such consumer must prove that predecessor's positive time explicitly 和 preserve the current packet unchanged.

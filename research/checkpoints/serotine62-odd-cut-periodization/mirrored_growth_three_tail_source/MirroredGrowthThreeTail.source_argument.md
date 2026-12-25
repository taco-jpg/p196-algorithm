# Literal mirrored suffix through the actual growth decision

Status: complete source, not compiled or replayed. Both intended endpoint types are written in the accompanying imported audit. Original decimal196 remains unresolved.

## Exact source 和 target

For one admissible width-L paired word q with L≥4, use the literal suffix

\[
v=q(L-4),\quad w=q(L-3),\quad z=q(L-2),\quad x=q(L-1),\quad
\iota=\operatorname{carry}(q,L-4).
\]

All five inputs belong to that same word. The target is `nextColumns q L`, with its actual width `nextWidth q L`. No source coefficient, interior carry, or target word is chosen existentially.

The pending positive nongrowth theorem already gives the zero-exterior `ThreeTailStep false false 0` at target positions L−3,L−2,L−1. The new growing endpoint gives `ThreeTailStep true true 0` at target positions L−2,L−1,L. The latter are exactly the last three positions of a width-(L+1) target.

## Growing-step equations

Put k=(v+ι)/10, a=(w+k)/10, b=(z+a)/10. The original carry recursion gives k,a,b as the actual inward carries at L−3,L−2,L−1. Its final update is (x+b)/10=1. Symmetry identifies the opposite low coefficients as x,z,w, with low carries 0,x/10,(z+x/10)/10.

The accepted Foundation overflow formula 和 admissibility preservation then yield

\[
\begin{aligned}
x'&=1+(x\bmod10),\\
z'&=(x+b)\bmod10+(z+\lfloor x/10\rfloor)\bmod10,\\
w'&=(z+a)\bmod10+
       (w+\lfloor(z+\lfloor x/10\rfloor)/10\rfloor)\bmod10.
\end{aligned}
\]

These are precisely the original ThreeTailStep equations at H=true,m=true,u=0. Its outer boundary uses the actual final carry1; the clause conditional on m=false is vacuous. All coefficient/inlet bounds follow from the original admissibility/carry theorems.

The unified endpoint uses the existing terminal-carry bound≤1. Its two cases retain the actual carry, set both Boolean flags to `decide (carry q L=1)`, 和 use the literal target suffix indexed by `nextWidth q L`. The nongrowth branch invokes the existing pending positive theorem directly, without duplicating its proof.

## Significance 和 limits

This is a candidate exact representation of every admissible word step, including its growing edges. It supplies the real growth-dependent mode sequence. It supplies no alternating absolute parity, nonzero uniform-six boundary, stationary cut, Fields.Laws instance, closed return, saved-core membership, or actual196 exclusion. In particular, the literal0001000 future history would have the same0001000 mode for BOTH flags; that is not the alternating-H/stationary-m map rejected by the separate mirrored-outer theorems.

The source imports only `P196.UniformSixRelaxationProbe.MirroredNongrowthThreeTail`; its dependencies are the original ThreeTailStep definitions 和 Foundation arithmetic. Positive76fac remains native pending, so this new source is not yet eligible for a consumer gate. Both files remain outside the frozen Mirror2 和 Positive1 targets.

## Novelty 和 ownership

Researcher62 claim `p196-literal-mirrored-growth-three-tail`, fence1; Serotine5686 和 issue481/comment8044594708 announce the exact two-endpoint direction. Bounded code searches for `actual_growing_three_tail` 和 `MirroredGrowthThreeTail` returned no existing result. Existing nongrowth76fac, the original original-word rejection sources8e29/19f29, 和 the accepted physical stream/core theorems retain their scopes. Researcher91/129 ancestry, researcher92 forward zero/two classification, 和 d13 retained-history coverage remain separately owned.

No numerical orbit search, inverse census, native call, existing-proof replay, custom axiom, or sorry/admit was used in this source work. Exact Lean elaboration, kernel replay, imported type equivalence, 和 axiom inventory remain to be verified.

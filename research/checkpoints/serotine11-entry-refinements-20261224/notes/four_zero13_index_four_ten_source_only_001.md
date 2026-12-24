# Actual value-ten case: constraints on both predecessors

Status: complete Lean source preparation, without native compilation, replay, or imported audit for the new endpoint. The source imports only the accepted actual double-growth module 和 researcher90's accepted carry-completion module. Frozen005 remains unchanged.

## Exact same-history statement

For the supplied `NongrowthRun t L 4 d e`, `t >= 110`, the supplied canonical actual source `g,W` at clock `t-4` with terminal carry1, 和 assumptions `e1=e3=0`, `e4=10`, the endpoint retains the original actual `h,U` at clock `t-5` supplied by the accepted double-growth theorem. Both full next-column equalities `h -> g` 和 `g -> e`, both width increments, 和 the full known prefix `h0=9,h1=9,h2=10,h3=9` remain in the conclusion.

The additional conclusions concern these same words:

- `g4=9`.
- `carry g 4=0` 和 `carry g (W-4)=1`.
- `h4=9`.
- `carry h (U-4)=0` 和 `U>=5`.

Here `g4` abbreviates `columnSum g W 4`; similarly for `h4` 和 `e4`. Index4 is the fifth physical paired coefficient.

## Argument

The accepted actual zero-gap prefix gives `g3=0`. Since the recursively computed carry into position3 is at most1, the carry into position4 is `(0+carry g 3)/10=0`.

Apply the accepted overflowing adjacent-residue identity at index4. The full actual `g -> e` equality 和 `e4=10` give

\[
10=(g_4\bmod10)+c_g(W-4).
\]

The reflected carry is at most1, the remainder at most9, 和 admissibility gives `g4<=18`. Equality therefore requires reflected carry1, remainder9, 和 `g4=9`. This is an equality case of the actual residue identity; no free carry bit is chosen.

The accepted actual double-growth theorem retains the same `h,U`. Its full output equality 和 `g3=0` identify researcher90's inward carry as `carry h (U-4)=0`. The authentic carry-completion theorem supplies `U>=5` 和

\[
g_4=9+((h_4+1)\bmod10).
\]

Since `g4=9` 和 `0<=h4<=18`, the only possible value is `h4=9`.

## Scope 和 reuse

The new endpoint is a necessary condition for the surviving value-ten case. It does not exclude that case, assert its occurrence, supply an unrelated inverse witness, or resolve P196. Researcher90 owns the complementary generic interior-marker analysis; this source neither proves nor assumes that result.

The local duplicate check inspected the existing nongrowth sources 和 the nearby `ZeroGapANinePort.fourth_and_inner_carry`. The latter concerns index3 in the complete-A `nineFourteen` word; it is not the same actual index4 condition.

Accepted imports are bound by actual004 intake `f3aa3b89` 和 R90 intake `3686b7a9`, including exact source/object bytes 和 original successful receipt identities. This source preparation executes no native command or seed scan.

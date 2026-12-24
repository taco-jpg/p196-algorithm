# Small index4: exact pullback through the actual history

Status: complete uncompiled Lean source. Native executions:0. Frozen005 和006 remain unchanged.

The retained actual history is `h,U` at clock `t-5`, the supplied `g,W` at `t-4`, 和 the selected four-run start `e,L` at `t-3`. The accepted double-growth endpoint supplies `U+1=W`, `W+1=L`, terminal carry1 for `h`, the prefix `[9,9,10,9]`, 和 both complete emitted-column equalities. The new premises are the same selected `e1=e3=0` 和 `e4<=8`.

## Earlier coefficient bound

Accepted `numeric196_width_bounds (t-5)`, with `t>=110`, gives `116<=4*U`, after canonical uniqueness identifies the width. Thus `U>=29`; the inspected indices 和 reflected positions are inside the physical words.

The accepted zero-gap prefix gives `g3=0`. Through the retained `h -> g` equality, researcher90's accepted prefix output fixes `carry h (U-4)=0`. Its accepted exact index4 formula gives

\[
g_4=9+((h_4+1)\bmod10).
\]

Symmetry identifies `h(U-5)=h4`. The actual carry recurrence at `U-4` is therefore

\[
0=\left\lfloor\frac{h_4+c_h(U-5)}{10}\right\rfloor,
\]

so `h4<=9`.

## Reflected carry is forced

From `g3=0` 和 the accepted carry bit bound, `carry g 4=0`. The overflowing adjacent-residue identity, transported through the same `g -> e` equality, becomes

\[
e_4=(g_4\bmod10)+c_g(W-4).
\]

If `h4=9`, the first formula gives `g4=9`, hence `e4>=9`, contradicting `e4<=8`. Thus `h4<=8` 和 `g4=h4+10>=10`.

Symmetry identifies the actual reflected coefficient `g(W-5)=g4`. Its carry recurrence forces `carry g (W-4)>=1`; the accepted bit bound then fixes this carry to1. This carry is derived from the same physical source, with no independent inward choice.

The formulas now give `e4=h4+1`, hence `h4<=7` 和 `g4=e4+9`.

## Retained conclusion 和 evidence

The single endpoint retains the original canonical `h,U`, both full transports, both width increments, the original four-coefficient prefix, `U>=29`, 和 the actual inward carry0, alongside the exact new coefficient equalities 和 actual `g` carry values.

Its imports are accepted actual004a2 和 accepted R90 Forward3. Their original intake hashes are `f3aa3b89` 和 `3686b7a9`. The transitive input set is the same154 accepted modules pinned by006; no005 or006 target is imported. The author API check is distinct from compilation 和 independent source review.

This is a necessary condition under the explicit small-value premise. It does not assert occurrence, exclude the small branch, or resolve P196. Researcher90's generic strip work remains separate.

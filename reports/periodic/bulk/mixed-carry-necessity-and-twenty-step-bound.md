# Mixed-carry necessity and the twenty-step uniform-bulk bound

## Exact source coverage

This package converts REPORT_204 Theorem 5 and its quantitative twenty-actual-step consequence. The statements allow arbitrary spatial period, arbitrary finite overflow itinerary, and a return up to rotation or reflection. The separate finite-template constant-piece bound in Theorem 4 is not covered.

## Physical carry semantics

`Step` uses the existing `PaperBulkFixedPoints.lowerDigit` and `upperDigit`, the exact schoolbook equations in opposite directions, bounded decimal coefficients, and the ordinary overflow shift by one. `CyclicStep` additionally requires a positive period and consistent periodic coefficient/carry streams. These are the source's stabilized bulk conditions, not an assumed linear transition.

For a phase with no coefficient below nine together with a coefficient above nine, all coefficients lie on one side of nine. Each bit-carry stream is then monotone around its spatial cycle. Periodicity forces it to be constant. The proof includes the all-nine row, whose two constant carry bits may differ.

With those derived constant bits, the normalized integer equations give the exact adjacent-difference maps:

- No overflow: `D'_i = 2*D_i`.
- Overflow: `D'_i = D_i + D_(i-1)`.

## Arbitrary return and quantitative amplification

A common divisor of all differences survives every step. Each no-overflow multiplies it by two. Rotations and reflections transport a common divisor back to the source; reflection also changes its sign, which the proof handles explicitly. Thus one returning cycle with a no-overflow induces an implication from a common factor d to a common factor 2d on the same starting word. Applying this implication five times gives factor32. Since every adjacent difference lies between -18 and18, the starting word must be constant. This argument does not assume five physical repetitions of the cycle.

The quantitative theorem separately proves a factor `2^r` after r four-step blocks, each containing a no-overflow. At r=5 every final difference vanishes. The source's twenty-step bound therefore holds with no fixed spatial-period cap.

## Ordinary numeric clock and retained hypotheses

`actualClock` is the carry of the actual iterated full decimal column word. The previously verified `PaperLowCenters.four_step_nonoverflow` is applied at each actual starting time; its time-shift identity derives the required no-overflow in every four-step block. `ordinary_twenty_step_collapse` derives admissibility from a canonical ordinary positive integer.

The supplied bulk must still obey the exact local `Step` equations throughout the interval. This is the source's persistence outside moving interfaces. The package does not infer that an arbitrary periodic word is embedded in a finite integer, or that a moving junction never replaces its coefficients. The ordinary-return convenience theorem uses duration at least four; the main return theorem allows any duration with an explicit no-overflow phase.

## Verification

Five modules compile with Lean4.19.0 and Std only. All eighteen registered endpoints are checked by the repository gate, including separate lean4checker replay and allowed-axiom audit. An independent read-only semantic review confirmed the source scope, rotation/reflection transport, and ordinary-clock bridge.

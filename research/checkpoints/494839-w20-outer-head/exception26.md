# Phase-26 defect: short physical contradiction

> **Formalization update (2026-12-23): the argument below is a historical preverification draft.** Its coupled phase-26 obstruction, including width 2 and the three independent laps, is now covered by the [W20ScalarT240 report](../../../reports/W20ScalarT240.md), [registered endpoints](../../../lean/registry.d/W20ScalarT240.json), and [ExceptionalHead.lean](../../../lean/P196/W20ScalarT240/ExceptionalHead.lean). The original pending-build wording remains below as history. The eight-profile relaxation and its example remain COMPUTED evidence; no accepted cap or ordinary returning centre is supplied. See the [current source map](README.md#current-source-and-evidence-map) for exact original and canonical file locations.

Status: analytic argument plus uncompiled Lean arithmetic draft. The complete
actual-edge adapter is being formalized separately; this is not yet an
established cap exclusion. The one-head finite checker is also awaiting Lean
compilation. Sources are the frozen original T240Spec and Tail at
`a351479a348b329da35aec31b55f87ca101a9594`.

For each k=0,1,2 consider times 26+80k through29+80k. No unknown rows, scalar
inlets, or carries are identified between laps. The known left ports agree.
Assume every row has width at least2. Write its first two coefficients x,y;
let c2 be the actual reverse-normalization carry entering y from the remainder
of that row. Then 0<=c2<=1, and the actual carry entering x is
c1=(y+c2)/10. Low normalization links the first two positions by
l1=(x+L)/10. These are actual sequential carries, not independent witnesses.

At phase26 the physical ports are L=1,H=1,d=6, clock1, advance0.
Suppose x26=12. Then x27=(12+1)%10+6=9. The second output is
y27=(y26+1)%10+(12+c1_26)%10 <=9+3=12.

At phase27 the ports are L=0,H=1, clock0, advance0. Since x27=9,
the exact high exit (9+c1_27)/10=1 and c1_27<=1 force c1_27=1.
Therefore (y27+c2_27)/10=1, and y27>=9. The first output x28 is9;
the second is y28=y27%10+(y27+c2_27)%10. With y27<=12 and c2_27<=1,
this gives y28 in {0,1,2,3,4,5,9}.

At phase28 the ports are L=1,H=0,d=5, clock1, advance1. Since x28=9,
the exact high exit forces c1_28=0. The consumed head equals5, as required.
The next row's first coefficient comes from the source's second position:
x29=(y28+1)%10+9. The one-head certificate gives x29=17; thus
y28 must be7 or17. This contradicts the preceding set.

This uses only three actual edges26,27,28 and the established domain at29.
It applies to width2 as well as larger widths: the third coefficient is never
referenced. At width2, c2 is exactly the scalar-side inlet; allowing any bit
is a sound weakening. Width1 can be excluded separately using the existing
`caps_scalar_tail` and the phase0 head domain (17 versus scalar8), or at the
defective phase26 itself (head12 versus actual scalar14/8/2 depending on lap).

Once x26=12 is excluded, the one-head domain gives x26=17. Exact phase25
and26 head equations then exclude the x25=6 and x27=9 branches. The only
remaining exceptional head family is phase45, where4 and9 merge to9.

The complete coherent two-column finite relaxation has exactly8 head profiles
over240 steps, corresponding to the independent phase45 choice on each lap.
Its only phase0 second coefficients are3 and12. The computation is saved in
`pair_profiles.py` and `outer_pair_profiles.json`; a relaxed witness with only
the t205 defect is in `outer_pair_offset0_T240.json`. None of these data claim
full capsB acceptance or a returning centre.

import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet
import P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

/-! SOURCE_ONLY_UNCOMPILED application audit. The fixed saved-data indices do not assert an actual196 occurrence. All original global hypotheses remain explicit. -/

example (q s : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hRoom : 23<N) (hGrow : carry q N=1)
    (hMap : ∀ r, r<N → nextColumns q N r=s r)
    (hNine : q 22=9) (hBack : backCarry q N 22=1)
    (hLow : carry q 23=0) (hSBack : backCarry s (N+1) 23=1) : False := by
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
    q s N 23 hq hs (by decide) hRoom hGrow hMap hNine hBack hLow hSBack

example (q s : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hRoom : 22+1<N) (hGrow : carry q N=1)
    (hMap : ∀ r, r<N+1 → nextColumns q N r=s r)
    (hNine : q 22=9) (hLow : carry q (22+1)=1)
    (hBack : backCarry q N 22=0)
    (hSBack : backCarry s (N+1) (22+1)=0) : False := by
  exact P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible
    q s N 22 hq hs hRoom hGrow hMap hNine hLow hBack hSBack

#print axioms P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
#print axioms P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible

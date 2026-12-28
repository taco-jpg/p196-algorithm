import P196.Direct196Nongrowth.ThreeGrowingNineSmallThirdCorridorEntry

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hFurtherRoom : i+2<L) (hThirdSmall : d (i+2)≤8) :
    d (i+1)=1 ∧
    ((f (i+1)=1 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=0 ∧ backCarry a (L+1) (i+1)=1) ∨
      (f (i+1)=9 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=1 ∧ backCarry a (L+1) (i+1)=0)) ∧
    (carry f (i+2)=0 ∧ carry a (i+2)=1 ∧ carry e (i+2)=0) := by
  exact P196.Direct196Nongrowth.ThreeGrowingNineSmallThirdCorridorEntry.three_growing_small_third_corridor_entry
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
    hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
    hFurtherRoom hThirdSmall

#print axioms P196.Direct196Nongrowth.ThreeGrowingNineSmallThirdCorridorEntry.three_growing_small_third_corridor_entry

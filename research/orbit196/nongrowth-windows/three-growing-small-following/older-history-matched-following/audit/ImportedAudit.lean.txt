import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingOlderMatched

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
    (m k j c b : Nat → Nat) (N : Nat)
    (hOlder :
      N+1=L ∧
      Admissible N m ∧ Admissible L k ∧ Admissible L j ∧
      Admissible L c ∧ Admissible L b ∧
      carry m N=1 ∧ carry k L=0 ∧ carry j L=0 ∧
      carry c L=0 ∧ carry b L=0 ∧
      (∀ r, r<N → nextColumns m N r=k r) ∧
      (∀ r, r<L → nextColumns k L r=j r) ∧
      (∀ r, r<L → nextColumns j L r=c r) ∧
      (∀ r, r<L → nextColumns c L r=b r) ∧
      (∀ r, r<L → nextColumns b L r=f r) ∧
      (m ((i-1)-1)=6 ∨ m ((i-1)-1)=15) ∧
      (carry k (i-1)=0 ∧ carry j (i-1)=1 ∧
        carry c (i-1)=0 ∧ carry b (i-1)=1) ∧
      (backCarry k L (i-1)=1 ∧ backCarry j L (i-1)=0 ∧
        backCarry c L (i-1)=1 ∧ backCarry b L (i-1)=1)) :
    (f (i+1)=1 ∨ f (i+1)=9) ∧ d (i+1)=1 := by
  exact P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingOlderMatched.three_growing_nine_small_following_older_matched_forces_one
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall m k j c b N hOlder

#print axioms P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingOlderMatched.three_growing_nine_small_following_older_matched_forces_one

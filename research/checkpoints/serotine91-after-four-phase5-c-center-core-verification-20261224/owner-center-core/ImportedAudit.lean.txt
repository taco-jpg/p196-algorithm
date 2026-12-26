import P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (A E L j : Nat)
    (he : Admissible E e) (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hLow : carry e (j+1)=1)
    (hOut : (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((j+1)+1))
  let theta := carry T (L-((j+1)+1))
  let phi := carry R (L-((j+1)+1))
  (u (j+1)=4 ∨ u (j+1)=7 ∨ u (j+1)=8) ∧ carry u ((j+1)+1)=0 ∧
  ((u (j+1)=4 ∧ T (j+1)=9 ∧ R (j+1)=9 ∧ Q (j+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((j+1)+1)=0 ∧ carry R ((j+1)+1)=0) ∨
   (u (j+1)=7 ∧ T (j+1)=14 ∧ R (j+1)=9 ∧ Q (j+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=0) ∨
   (u (j+1)=7 ∧ T (j+1)=15 ∧ R (j+1)=10 ∧ Q (j+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=1) ∨
   (u (j+1)=7 ∧ T (j+1)=15 ∧ R (j+1)=10 ∧ Q (j+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=1) ∨
   (u (j+1)=7 ∧ T (j+1)=15 ∧ R (j+1)=11 ∧ Q (j+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=1) ∨
   (u (j+1)=8 ∧ T (j+1)=16 ∧ R (j+1)=12 ∧ Q (j+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=1) ∨
   (u (j+1)=8 ∧ T (j+1)=17 ∧ R (j+1)=14 ∧ Q (j+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((j+1)+1)=1 ∧ carry R ((j+1)+1)=1))))
    (hEP : ((u (j+1)=4 → e (j+1)=9 ∧ carry e (E-(j+1))=0 ∧ carry e (E-((j+1)+1))=0 ∧ carry e ((j+1)+1)=1) ∧
  (u (j+1)=7 → (e (j+1)=2 ∧ carry e (E-(j+1))=0 ∧ carry e ((j+1)+1)=0) ∨
    (e (j+1)=11 ∧ carry e (E-(j+1))=1 ∧ carry e ((j+1)+1)=1)) ∧
  (u (j+1)=8 → (e (j+1)=3 ∧ carry e (E-(j+1))=0 ∧ carry e ((j+1)+1)=0) ∨
    (e (j+1)=12 ∧ carry e (E-(j+1))=1 ∧ carry e ((j+1)+1)=1))))
    (hHalf : j<A/2) :
    j+1<A/2 := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore.exact_after_four_profiles_force_center_gap e u A E L j he hAE hEL heg heu hU0 hLow hOut hEP hHalf

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore.exact_after_four_profiles_force_center_gap

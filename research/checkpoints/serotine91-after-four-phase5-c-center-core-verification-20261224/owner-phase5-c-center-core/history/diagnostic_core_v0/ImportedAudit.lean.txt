import P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (A E L w : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1) (hw0 : 1≤w) (hHalf : w≤A/2)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQ1 : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hProfile : (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
  u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
  carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
  carry T (w+1)=1 ∧ carry T (L-(w+1))=0 ∧
  carry R (w+1)=1 ∧ carry R (L-(w+1))=1 ∧
  Q (w-1)=9 ∧ carry Q w=1 ∧
  carry Q (L-(w-1))=0 ∧ carry Q (L-w)=0 ∧
  carry S w=0 ∧ carry S (L+1-w)=1 ∧
  carry Z w=1 ∧ carry Z (L+1-w)=0))
    (hsmall : let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      ∀ j, j<L+1 → W j≤9) :
    w<A/2 := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore.exact_phase_five_c_profile_forces_second_center_gap e u A E L w he hu hAE hEL hw0 hHalf heg heu hU0 hT0 hR0 hQ1 hS0 hZ0 hProfile hsmall

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore.exact_phase_five_c_profile_forces_second_center_gap

import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E = A+1) (hEL : L = E+1)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae : ∀ j, j < E → nextColumns a A j = e j)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hstate : (
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
    ))
    (hLeft : 2*i+1 ≤ E) :
    ∃ r, r < (E-1)/2-i ∧
      (
  ((alternatingPhase k r) = 4 ∨ (alternatingPhase k r) = 5) ∧
  a (i+r) = (alternatingPhase k r) + 9 * carry a (A-(i+r)) ∧
  carry a ((i+r)+1) = carry a (A-(i+r)) ∧
  e (i+r) = 9 ∧ carry e ((i+r)+1) = 0 ∧
  carry e (E-(i+r)) = 1 ∧ carry e (E-((i+r)+1)) = 1 ∧
  carry u ((i+r)+1) = 1 ∧ carry u (L-((i+r)+1)) = 0 ∧
  carry (nextColumns u L) ((i+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((i+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((i+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+r)+1)) = 1
    ) ∧
      u (i+r+1) = 4 ∧
      (∀ j, j < r → u (i+j+1) = 9) ∧
      (∀ j, j ≤ r → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u (i+j+1) = 4 ∨ u (i+j+1) = 9) ∧
  carry u (L-((i+j+1)+1)) = 0 ∧ T (i+j+1) = 9 ∧ carry T (L-((i+j+1)+1)) = 1 ∧
  R (i+j+1) = 9 ∧ carry R (L-((i+j+1)+1)) = 1 ∧ Q (i+j+1) = 9 ∧
  carry T ((i+j+1)+1) = 0 ∧ carry R ((i+j+1)+1) = 0 ∧
  ((u (i+j+1) = 4 ∧ carry u ((i+j+1)+1) = 0) ∨
   (u (i+j+1) = 9 ∧ carry u ((i+j+1)+1) = 1))
      )) ∧
      i+r+1 < (E-1)/2 := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter.same_rows_first_four_before_e_center a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hstate hLeft

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter.same_rows_first_four_before_e_center

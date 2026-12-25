import P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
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
    (hroom : i+1 < A)
    (hstate : ((k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1))
    (hFour : u (i+1) = 4) :
    ((k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1) ∧
    ((u (i+1) = 4 ∨ u (i+1) = 9) ∧
  carry u (L-((i+1)+1)) = 0 ∧ nextColumns u L (i+1) = 9 ∧
  carry (nextColumns u L) (L-((i+1)+1)) = 1 ∧
  nextColumns (nextColumns u L) L (i+1) = 9 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+1)+1)) = 1 ∧
  nextColumns (nextColumns (nextColumns u L) L) L (i+1) = 9 ∧
  carry (nextColumns u L) ((i+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) ((i+1)+1) = 0 ∧
  ((u (i+1) = 4 ∧ carry u ((i+1)+1) = 0) ∨
   (u (i+1) = 9 ∧ carry u ((i+1)+1) = 1))) ∧
    (e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_first_four_phase a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour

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
    (hstate : ((k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) (n : Nat) :
    i+n < A →
    ((∃ j, j < n ∧
      (((alternatingPhase k j) = 4 ∨ (alternatingPhase k j) = 5) ∧
  a (i+j) = (alternatingPhase k j) + 9 * carry a (A-(i+j)) ∧
  carry a ((i+j)+1) = carry a (A-(i+j)) ∧
  e (i+j) = 9 ∧ carry e ((i+j)+1) = 0 ∧
  carry e (E-(i+j)) = 1 ∧ carry e (E-((i+j)+1)) = 1 ∧
  carry u ((i+j)+1) = 1 ∧ carry u (L-((i+j)+1)) = 0 ∧
  carry (nextColumns u L) ((i+j)+1) = 0 ∧
  carry (nextColumns u L) (L-((i+j)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((i+j)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+j)+1)) = 1) ∧
      u (i+j+1) = 4 ∧
      (∀ r, r < j → u (i+r+1) = 9) ∧
      (∀ r, r ≤ j → ((u (i+r+1) = 4 ∨ u (i+r+1) = 9) ∧
  carry u (L-((i+r+1)+1)) = 0 ∧ nextColumns u L (i+r+1) = 9 ∧
  carry (nextColumns u L) (L-((i+r+1)+1)) = 1 ∧
  nextColumns (nextColumns u L) L (i+r+1) = 9 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+r+1)+1)) = 1 ∧
  nextColumns (nextColumns (nextColumns u L) L) L (i+r+1) = 9 ∧
  carry (nextColumns u L) ((i+r+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) ((i+r+1)+1) = 0 ∧
  ((u (i+r+1) = 4 ∧ carry u ((i+r+1)+1) = 0) ∨
   (u (i+r+1) = 9 ∧ carry u ((i+r+1)+1) = 1))))) ∨
    ((((alternatingPhase k n) = 4 ∨ (alternatingPhase k n) = 5) ∧
  a (i+n) = (alternatingPhase k n) + 9 * carry a (A-(i+n)) ∧
  carry a ((i+n)+1) = carry a (A-(i+n)) ∧
  e (i+n) = 9 ∧ carry e ((i+n)+1) = 0 ∧
  carry e (E-(i+n)) = 1 ∧ carry e (E-((i+n)+1)) = 1 ∧
  carry u ((i+n)+1) = 1 ∧ carry u (L-((i+n)+1)) = 0 ∧
  carry (nextColumns u L) ((i+n)+1) = 0 ∧
  carry (nextColumns u L) (L-((i+n)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((i+n)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+n)+1)) = 1) ∧
      (∀ r, r < n → u (i+r+1) = 9) ∧
      (∀ r, r < n → ((u (i+r+1) = 4 ∨ u (i+r+1) = 9) ∧
  carry u (L-((i+r+1)+1)) = 0 ∧ nextColumns u L (i+r+1) = 9 ∧
  carry (nextColumns u L) (L-((i+r+1)+1)) = 1 ∧
  nextColumns (nextColumns u L) L (i+r+1) = 9 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+r+1)+1)) = 1 ∧
  nextColumns (nextColumns (nextColumns u L) L) L (i+r+1) = 9 ∧
  carry (nextColumns u L) ((i+r+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) ((i+r+1)+1) = 0 ∧
  ((u (i+r+1) = 4 ∧ carry u ((i+r+1)+1) = 0) ∨
   (u (i+r+1) = 9 ∧ carry u ((i+r+1)+1) = 1)))))) ∧
    (∀ j, j < n →
      (((alternatingPhase k j) = 4 ∨ (alternatingPhase k j) = 5) ∧
  a (i+j) = (alternatingPhase k j) + 9 * carry a (A-(i+j)) ∧
  carry a ((i+j)+1) = carry a (A-(i+j)) ∧
  e (i+j) = 9 ∧ carry e ((i+j)+1) = 0 ∧
  carry e (E-(i+j)) = 1 ∧ carry e (E-((i+j)+1)) = 1 ∧
  carry u ((i+j)+1) = 1 ∧ carry u (L-((i+j)+1)) = 0 ∧
  carry (nextColumns u L) ((i+j)+1) = 0 ∧
  carry (nextColumns u L) (L-((i+j)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((i+j)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+j)+1)) = 1) →
      u (i+j+1) = 4 →
      ((u (i+j+1) = 4 ∨ u (i+j+1) = 9) ∧
  carry u (L-((i+j+1)+1)) = 0 ∧ nextColumns u L (i+j+1) = 9 ∧
  carry (nextColumns u L) (L-((i+j+1)+1)) = 1 ∧
  nextColumns (nextColumns u L) L (i+j+1) = 9 ∧
  carry (nextColumns (nextColumns u L) L) (L-((i+j+1)+1)) = 1 ∧
  nextColumns (nextColumns (nextColumns u L) L) L (i+j+1) = 9 ∧
  carry (nextColumns u L) ((i+j+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) ((i+j+1)+1) = 0 ∧
  ((u (i+j+1) = 4 ∧ carry u ((i+j+1)+1) = 0) ∨
   (u (i+j+1) = 9 ∧ carry u ((i+j+1)+1) = 1))) ∧
      (e ((i+j)+1) = 14 ∧ carry e (((i+j)+1)+1) = 1 ∧
  carry e (E-((i+j)+1)) = 1 ∧ carry e (E-(((i+j)+1)+1)) ≤ 1 ∧
  carry a ((i+j)+1) ≤ 1 ∧ carry a (A-((i+j)+1)) ≤ 1 ∧
  carry a (((i+j)+1)+1) ≤ 1 ∧ carry a (A-(((i+j)+1)+1)) ≤ 1 ∧
  (((alternatingPhase k j) = 4 ∧ a (i+j) = 4 ∧ a ((i+j)+1) = 9 ∧
      carry a ((i+j)+1) = 0 ∧ carry a (A-(i+j)) = 0 ∧
      carry a (A-((i+j)+1)) = 1 ∧ carry a (((i+j)+1)+1) = 0 ∧
      carry a (A-(((i+j)+1)+1)) = 1 ∧ ((i+j)+1)+1 < A) ∨
   ((alternatingPhase k j) = 5 ∧ a (i+j) = 5 ∧ a ((i+j)+1) = 9 ∧
      carry a ((i+j)+1) = 0 ∧ carry a (A-(i+j)) = 0 ∧
      carry a (A-((i+j)+1)) = 0 ∧ carry a (((i+j)+1)+1) = 0 ∧
      carry a (A-(((i+j)+1)+1)) = 0 ∧ ((i+j)+1)+1 < A) ∨
   ((alternatingPhase k j) = 5 ∧ a ((i+j)+1) = 18 ∧ carry a (A-((i+j)+1)) = 1 ∧
      carry a (((i+j)+1)+1) = 1 ∧ a (i+j) = 5 + 9 * carry a ((i+j)+1))))) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_nine_run_or_first_four_with_phase a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hstate n

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_first_four_phase
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_nine_run_or_first_four_with_phase

import P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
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
    (hFour : u (i+1) = 4)
    (hNextRoom : (i+1)+1<A)
    (hNextQ : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q ((i+1)+1)=0 ∨ Q ((i+1)+1)=1 ∨ Q ((i+1)+1)=2 ∨
      Q ((i+1)+1)=4 ∨ Q ((i+1)+1)=9) :
    (((k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u (i+1) = 4 ∨ u (i+1) = 9) ∧
  carry u (L-((i+1)+1)) = 0 ∧ T (i+1) = 9 ∧ carry T (L-((i+1)+1)) = 1 ∧
  R (i+1) = 9 ∧ carry R (L-((i+1)+1)) = 1 ∧ Q (i+1) = 9 ∧
  carry T ((i+1)+1) = 0 ∧ carry R ((i+1)+1) = 0 ∧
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
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1))))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(((i+1)+1)+1))
  let theta := carry T (L-(((i+1)+1)+1))
  let phi := carry R (L-(((i+1)+1)+1))
  (u ((i+1)+1)=4 ∨ u ((i+1)+1)=7 ∨ u ((i+1)+1)=8) ∧ carry u (((i+1)+1)+1)=0 ∧
  ((u ((i+1)+1)=4 ∧ T ((i+1)+1)=9 ∧ R ((i+1)+1)=9 ∧ Q ((i+1)+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T (((i+1)+1)+1)=0 ∧ carry R (((i+1)+1)+1)=0) ∨
   (u ((i+1)+1)=7 ∧ T ((i+1)+1)=14 ∧ R ((i+1)+1)=9 ∧ Q ((i+1)+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=0) ∨
   (u ((i+1)+1)=7 ∧ T ((i+1)+1)=15 ∧ R ((i+1)+1)=10 ∧ Q ((i+1)+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=1) ∨
   (u ((i+1)+1)=7 ∧ T ((i+1)+1)=15 ∧ R ((i+1)+1)=10 ∧ Q ((i+1)+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=1) ∨
   (u ((i+1)+1)=7 ∧ T ((i+1)+1)=15 ∧ R ((i+1)+1)=11 ∧ Q ((i+1)+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=1) ∨
   (u ((i+1)+1)=8 ∧ T ((i+1)+1)=16 ∧ R ((i+1)+1)=12 ∧ Q ((i+1)+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=1) ∨
   (u ((i+1)+1)=8 ∧ T ((i+1)+1)=17 ∧ R ((i+1)+1)=14 ∧ Q ((i+1)+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (((i+1)+1)+1)=1 ∧ carry R (((i+1)+1)+1)=1))) ∧
    ((u ((i+1)+1)=4 → e ((i+1)+1)=9 ∧ carry e (E-((i+1)+1))=0 ∧ carry e (E-(((i+1)+1)+1))=0 ∧ carry e (((i+1)+1)+1)=1) ∧
  (u ((i+1)+1)=7 → (e ((i+1)+1)=2 ∧ carry e (E-((i+1)+1))=0 ∧ carry e (((i+1)+1)+1)=0) ∨
    (e ((i+1)+1)=11 ∧ carry e (E-((i+1)+1))=1 ∧ carry e (((i+1)+1)+1)=1)) ∧
  (u ((i+1)+1)=8 → (e ((i+1)+1)=3 ∧ carry e (E-((i+1)+1))=0 ∧ carry e (((i+1)+1)+1)=0) ∨
    (e ((i+1)+1)=12 ∧ carry e (E-((i+1)+1))=1 ∧ carry e (((i+1)+1)+1)=1))) ∧
    (let j := i+1
  let z := j+1
  (k=4 →
    (u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=0 ∧ carry a (A-(z+1))=1) ∨
    (u z=7 ∧ e z=2 ∧ a z=12 ∧ carry a (z+1)=1) ∨
    (u z=8 ∧ e z=3 ∧ a z=13 ∧ carry a (z+1)=1)) ∧
  (k=5 → a j=9 →
    (u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
    (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
    (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0)) ∧
  (k=5 → a j=18 →
    (carry a (A-z)=0 ∧
      ((u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
       (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
       (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0))) ∨
    (carry a (A-z)=1 ∧
      ((u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=1 ∧ carry a (A-(z+1))=1) ∨
       (u z=7 ∧ e z=11 ∧ a z=11 ∧ carry a (z+1)=1) ∨
       (u z=8 ∧ e z=12 ∧ a z=12 ∧ carry a (z+1)=1))))) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_after_first_four_with_ordinary_cover a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour hNextRoom hNextQ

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
    (((k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u (i+1) = 4 ∨ u (i+1) = 9) ∧
  carry u (L-((i+1)+1)) = 0 ∧ T (i+1) = 9 ∧ carry T (L-((i+1)+1)) = 1 ∧
  R (i+1) = 9 ∧ carry R (L-((i+1)+1)) = 1 ∧ Q (i+1) = 9 ∧
  carry T ((i+1)+1) = 0 ∧ carry R ((i+1)+1) = 0 ∧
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
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1))))) ∧
    ∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  a ((i+1)+1) = nextPhase + 9 * carry a (A-((i+1)+1)) ∧
  carry a (((i+1)+1)+1) = carry a (A-((i+1)+1)) ∧
  e ((i+1)+1) = 9 ∧ carry e (((i+1)+1)+1) = 0 ∧
  carry e (E-((i+1)+1)) = 1 ∧ carry e (E-(((i+1)+1)+1)) = 1 ∧
  carry u (((i+1)+1)+1) = 1 ∧ carry u (L-(((i+1)+1)+1)) = 0 ∧
  carry (nextColumns u L) (((i+1)+1)+1) = 0 ∧
  carry (nextColumns u L) (L-(((i+1)+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (((i+1)+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(((i+1)+1)+1)) = 1) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_first_four_precludes_immediate_nine_state a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_after_first_four_with_ordinary_cover
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_first_four_precludes_immediate_nine_state

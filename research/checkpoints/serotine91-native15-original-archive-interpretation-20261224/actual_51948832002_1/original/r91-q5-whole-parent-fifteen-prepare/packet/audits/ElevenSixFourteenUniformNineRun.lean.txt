import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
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
    (hstate : (
      ((k) = 4 ∨ (k) = 5) ∧
      a (i) = (k) + 9 * carry a (A-(i)) ∧
      carry a ((i)+1) = carry a (A-(i)) ∧
      e (i) = 9 ∧ carry e ((i)+1) = 0 ∧
      carry e (E-(i)) = 1 ∧ carry e (E-((i)+1)) = 1 ∧
      carry u ((i)+1) = 1 ∧ carry u (L-((i)+1)) = 0 ∧
      carry (nextColumns u L) ((i)+1) = 0 ∧
      carry (nextColumns u L) (L-((i)+1)) = 1 ∧
      carry (nextColumns (nextColumns u L) L) ((i)+1) = 0 ∧
      carry (nextColumns (nextColumns u L) L) (L-((i)+1)) = 1)) :
    (
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      (u (i+1) = 4 ∨ u (i+1) = 9) ∧
      carry u (L-((i+1)+1)) = 0 ∧ T (i+1) = 9 ∧
      carry T (L-((i+1)+1)) = 1 ∧ R (i+1) = 9 ∧
      carry R (L-((i+1)+1)) = 1 ∧ Q (i+1) = 9 ∧
      carry T ((i+1)+1) = 0 ∧ carry R ((i+1)+1) = 0 ∧
      ((u (i+1) = 4 ∧ carry u ((i+1)+1) = 0) ∨
       (u (i+1) = 9 ∧ carry u ((i+1)+1) = 1))) ∧
    (u (i+1) = 9 → (
      ((9-k) = 4 ∨ (9-k) = 5) ∧
      a (i+1) = (9-k) + 9 * carry a (A-(i+1)) ∧
      carry a ((i+1)+1) = carry a (A-(i+1)) ∧
      e (i+1) = 9 ∧ carry e ((i+1)+1) = 0 ∧
      carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) = 1 ∧
      carry u ((i+1)+1) = 1 ∧ carry u (L-((i+1)+1)) = 0 ∧
      carry (nextColumns u L) ((i+1)+1) = 0 ∧
      carry (nextColumns u L) (L-((i+1)+1)) = 1 ∧
      carry (nextColumns (nextColumns u L) L) ((i+1)+1) = 0 ∧
      carry (nextColumns (nextColumns u L) L) (L-((i+1)+1)) = 1)) :=
  P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_step a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate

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
      ((k) = 4 ∨ (k) = 5) ∧
      a (i) = (k) + 9 * carry a (A-(i)) ∧
      carry a ((i)+1) = carry a (A-(i)) ∧
      e (i) = 9 ∧ carry e ((i)+1) = 0 ∧
      carry e (E-(i)) = 1 ∧ carry e (E-((i)+1)) = 1 ∧
      carry u ((i)+1) = 1 ∧ carry u (L-((i)+1)) = 0 ∧
      carry (nextColumns u L) ((i)+1) = 0 ∧
      carry (nextColumns u L) (L-((i)+1)) = 1 ∧
      carry (nextColumns (nextColumns u L) L) ((i)+1) = 0 ∧
      carry (nextColumns (nextColumns u L) L) (L-((i)+1)) = 1)) (n : Nat) :
    i+n < A →
    (∃ j, j < n ∧
      (
      ((P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k j) = 4 ∨ (P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k j) = 5) ∧
      a (i+j) = (P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k j) + 9 * carry a (A-(i+j)) ∧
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
      (∀ r, r ≤ j → (
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      (u (i+r+1) = 4 ∨ u (i+r+1) = 9) ∧
      carry u (L-((i+r+1)+1)) = 0 ∧ T (i+r+1) = 9 ∧
      carry T (L-((i+r+1)+1)) = 1 ∧ R (i+r+1) = 9 ∧
      carry R (L-((i+r+1)+1)) = 1 ∧ Q (i+r+1) = 9 ∧
      carry T ((i+r+1)+1) = 0 ∧ carry R ((i+r+1)+1) = 0 ∧
      ((u (i+r+1) = 4 ∧ carry u ((i+r+1)+1) = 0) ∨
       (u (i+r+1) = 9 ∧ carry u ((i+r+1)+1) = 1))))) ∨
    ((
      ((P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k n) = 4 ∨ (P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k n) = 5) ∧
      a (i+n) = (P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.alternatingPhase k n) + 9 * carry a (A-(i+n)) ∧
      carry a ((i+n)+1) = carry a (A-(i+n)) ∧
      e (i+n) = 9 ∧ carry e ((i+n)+1) = 0 ∧
      carry e (E-(i+n)) = 1 ∧ carry e (E-((i+n)+1)) = 1 ∧
      carry u ((i+n)+1) = 1 ∧ carry u (L-((i+n)+1)) = 0 ∧
      carry (nextColumns u L) ((i+n)+1) = 0 ∧
      carry (nextColumns u L) (L-((i+n)+1)) = 1 ∧
      carry (nextColumns (nextColumns u L) L) ((i+n)+1) = 0 ∧
      carry (nextColumns (nextColumns u L) L) (L-((i+n)+1)) = 1) ∧
      (∀ r, r < n → u (i+r+1) = 9) ∧
      (∀ r, r < n → (
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      (u (i+r+1) = 4 ∨ u (i+r+1) = 9) ∧
      carry u (L-((i+r+1)+1)) = 0 ∧ T (i+r+1) = 9 ∧
      carry T (L-((i+r+1)+1)) = 1 ∧ R (i+r+1) = 9 ∧
      carry R (L-((i+r+1)+1)) = 1 ∧ Q (i+r+1) = 9 ∧
      carry T ((i+r+1)+1) = 0 ∧ carry R ((i+r+1)+1) = 0 ∧
      ((u (i+r+1) = 4 ∧ carry u ((i+r+1)+1) = 0) ∨
       (u (i+r+1) = 9 ∧ carry u ((i+r+1)+1) = 1))))) :=
  P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_or_first_four a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hstate n

example :
    ∃ u13 u14 q13 q14 : Nat,
      u13 = 4 ∧ u14 = 7 ∧ q13 = 9 ∧ q14 = 0 ∧
      (
      (0 ≤ 18 ∧ 9 ≤ 18 ∧ 3 ≤ 18) ∧
      (4 ≤ 18 ∧ 9 ≤ 18 ∧ 12 ≤ 18) ∧
      (9 ≤ 18 ∧ 14 ≤ 18 ∧ 2 ≤ 18) ∧
      (14 ≤ 18 ∧ u13 ≤ 18 ∧ u14 ≤ 18) ∧
      (9 ≤ 18 ∧ 9 ≤ 18 ∧ 15 ≤ 18) ∧
      (9 ≤ 18 ∧ 9 ≤ 18 ∧ 10 ≤ 18) ∧
      (9 ≤ 18 ∧ q13 ≤ 18 ∧ q14 ≤ 18) ∧
      (9 ≤ 18 ∧ 9 ≤ 18 ∧ 10 ≤ 18) ∧
      (9 ≤ 18 ∧ 9 ≤ 18 ∧ 0 ≤ 18) ∧
      (9 ≤ 18 ∧ 9 ≤ 18 ∧ 1 ≤ 18) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
      (0 = (9+0)/10) ∧
      (0 = (9+0)/10) ∧
      (0 = (9+0)/10) ∧
      (1 = (9+1)/10) ∧
      (1 = (14+0)/10) ∧
      (1 = (14+0)/10) ∧
      (0 = (u13+1)/10) ∧
      (0 = (u13+0)/10) ∧
      (0 = (9+0)/10) ∧
      (1 = (9+1)/10) ∧
      (0 = (9+0)/10) ∧
      (1 = (9+1)/10) ∧
      (1 = (q13+1)/10) ∧
      (0 = (q13+0)/10) ∧
      (0 = (9+0)/10) ∧
      (1 = (9+1)/10) ∧
      (1 = (9+1)/10) ∧
      (0 = (9+0)/10) ∧
      (9+10*0 = (9+0)%10+0+0) ∧
      (14+10*0 = (9+0)%10+4+1) ∧
      (u13+10*1 = (14+0)%10+9+1) ∧
      (9+10*0 = (q13+1)%10+9+0) ∧
      (9 = (u13+1)%10+(u13+0)%10) ∧
      (9 = (9+0)%10+(9+1)%10) ∧
      (q13 = (9+0)%10+(9+1)%10) ∧
      (9 = (9+0)%10+(9+1)%10) ∧
      (9 = (9+1)%10+(9+0)%10) ∧
      (0 = (3+0)/10) ∧
      (0 = (3+0)/10) ∧
      (1 = (12+0)/10) ∧
      (1 = (12+0)/10) ∧
      (0 = (2+1)/10) ∧
      (0 = (2+0)/10) ∧
      (0 = (u14+0)/10) ∧
      (0 = (u14+1)/10) ∧
      (1 = (15+0)/10) ∧
      (1 = (15+0)/10) ∧
      (1 = (10+0)/10) ∧
      (1 = (10+0)/10) ∧
      (0 = (q14+1)/10) ∧
      (0 = (q14+0)/10) ∧
      (1 = (10+0)/10) ∧
      (1 = (10+0)/10) ∧
      (0 = (0+1)/10) ∧
      (0 = (0+0)/10) ∧
      (12+10*0 = (3+0)%10+9+0) ∧
      (2+10*1 = (12+0)%10+9+1) ∧
      (u14+10*1 = (2+1)%10+14+0) ∧
      (10+10*0 = (q14+1)%10+q13+0) ∧
      (15 = (u14+0)%10+(u14+1)%10) ∧
      (10 = (15+0)%10+(15+0)%10) ∧
      (q14 = (10+0)%10+(10+0)%10) ∧
      (0 = (10+0)%10+(10+0)%10) ∧
      (1 = (0+1)%10+(0+0)%10) ∧
      (9 ≤ (9 : Nat) ∧ 9 ≤ (9 : Nat) ∧ 1 ≤ (9 : Nat)) ∧
      (q14 = 0 ∨ q14 = 1 ∨ q14 = 2 ∨ q14 = 4 ∨ q14 = 9)) :=
  P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.local_four_exit_diagram

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_step
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_or_first_four
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.local_four_exit_diagram

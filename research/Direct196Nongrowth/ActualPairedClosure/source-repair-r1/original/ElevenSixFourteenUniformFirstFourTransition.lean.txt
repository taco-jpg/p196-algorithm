import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun

/-!
Parameterized first-four phase classification for the supplied A/E/U rows.
The existing finite run and its selected exit are retained. The A=18 arm
keeps its original room bound; no uniform post-exit closure is claimed.
No GrowingNineUpperCutBoundary theorem or missing accepted object is rebuilt.
Source-only until original strict compilation, replay, and full-type audit.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction ElevenSixFourteenUniformNineRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FirstFourPhaseProfile (a e : Nat → Nat) (A E i k : Nat) : Prop :=
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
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
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem next_room_of_zero_low (a : Nat → Nat) (A j : Nat)
    (hag : carry a A = 1) (hj : j < A)
    (hz : carry a (j+1) = 0) : j+1 < A := by
  by_cases hroom : j+1 < A
  · exact hroom
  · have heq : j+1 = A := by omega
    have hzA : carry a A = 0 := by simpa only [heq] using hz
    omega

private theorem first_four_scalar (x k b c p d : Nat)
    (hk : k = 4 ∨ k = 5)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (hback : c = (x+d)/10) (hlow : p = (x+b)/10)
    (hbalance : x+k+c = 14+10*p) :
    (k = 4 ∧ x = 9 ∧ b = 0 ∧ c = 1 ∧ p = 0 ∧ d = 1) ∨
    (k = 5 ∧ x = 9 ∧ b = 0 ∧ c = 0 ∧ p = 0 ∧ d = 0) ∨
    (k = 5 ∧ x = 18 ∧ c = 1 ∧ p = 1) := by
  rcases hk with hk4 | hk5
  · have hp0 : p = 0 := by omega
    have hc1 : c = 1 := by
      by_cases hc0 : c = 0
      · have hx10 : x = 10 := by omega
        omega
      · omega
    exact Or.inl ⟨hk4,by omega,by omega,hc1,hp0,by omega⟩
  · have hpCases : p = 0 ∨ p = 1 := by omega
    rcases hpCases with hp0 | hp1
    · have hc0 : c = 0 := by
        by_cases hc1 : c = 1
        · have hx8 : x = 8 := by omega
          omega
        · omega
      exact Or.inr (Or.inl ⟨hk5,by omega,by omega,hc0,hp0,by omega⟩)
    · exact Or.inr (Or.inr ⟨hk5,by omega,by omega,hp1⟩)

theorem same_rows_first_four_phase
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
    (hstate : NineRunState a e u A E L i k)
    (hFour : u (i+1) = 4) :
    NineRunState a e u A E L i k ∧
    OutgoingNineProfile u L (i+1) ∧
    FirstFourPhaseProfile a e A E i k := by
  have hretained := hstate
  have hparent := same_rows_nine_run_step a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate
  unfold NineRunState at hstate
  obtain ⟨hk,haPrevious,haLow,hePrevious,heLow,heBackPrevious,heBack,
    _hUL,_hUB,_hTL,_hTB,_hRL,_hRB⟩ := hstate
  have hiE : i+1 < E := by omega
  have hiL : i+1 < L := by omega
  have hprev : (i+1)-1 = i := by omega
  have haOut := output_bounded a (i+1)
  have haLowBound := carry_bounded a A ha.2.2.1 (i+1) (by omega)
  have haBackBound := carry_bounded a A ha.2.2.1 (A-(i+1))
    (Nat.sub_le A (i+1))
  have haLowNextBound := carry_bounded a A ha.2.2.1 ((i+1)+1) (by omega)
  have haBackNextBound := carry_bounded a A ha.2.2.1 (A-((i+1)+1))
    (Nat.sub_le A ((i+1)+1))
  have heBalance := growth_identity a A (i+1) ha hag (by omega) hroom
  rw [hprev,hae (i+1) hiE,haPrevious] at heBalance
  have hkUpper : k ≤ 5 := by
    rcases hk with h4 | h5 <;> omega
  have heUpper : e (i+1) ≤ 15 := by omega
  have heReflection := back_equation e E (i+1) he hiE
  rw [heBack] at heReflection
  have heBackNextBound := carry_bounded e E he.2.2.1 (E-((i+1)+1))
    (Nat.sub_le E ((i+1)+1))
  have heLower : 9 ≤ e (i+1) := by omega
  have huBalance := growth_identity e E (i+1) he heg (by omega) hiE
  rw [hprev,heu (i+1) hiL,heBackPrevious,hePrevious,heBack] at huBalance
  have huOutput : u (i+1) = output e (i+1) := by omega
  have heColumn := column_equation e (i+1)
  change output e (i+1)+10*carry e ((i+1)+1) =
    e (i+1)+carry e (i+1) at heColumn
  rw [heLow,Nat.add_zero] at heColumn
  have heFourteen : e (i+1) = 14 := by omega
  have heLowNext : carry e ((i+1)+1) = 1 := by omega
  have haColumn := column_equation a (i+1)
  change output a (i+1)+10*carry a ((i+1)+1) =
    a (i+1)+carry a (i+1) at haColumn
  rw [haLow] at haColumn
  have haBalance :
      a (i+1)+k+carry a (A-(i+1)) =
        14+10*carry a ((i+1)+1) := by omega
  have haReflection := back_equation a A (i+1) ha hroom
  have haLowEquation :
      carry a ((i+1)+1) =
        (a (i+1)+carry a (i+1))/10 := by rfl
  have hcases := first_four_scalar (a (i+1)) k (carry a (i+1))
    (carry a (A-(i+1))) (carry a ((i+1)+1)) (carry a (A-((i+1)+1)))
    hk (ha.2.2.1 (i+1) hroom) haLowBound haBackBound haBackNextBound
    haReflection haLowEquation haBalance
  refine ⟨hretained,hparent.1,?_⟩
  unfold FirstFourPhaseProfile
  refine ⟨heFourteen,heLowNext,heBack,heBackNextBound,
    haLowBound,haBackBound,haLowNextBound,haBackNextBound,?_⟩
  rcases hcases with h4 | h5
  · obtain ⟨hk4,haNine,hLowZero,hBackOne,hLowNextZero,hBackNextOne⟩ := h4
    have hPreviousBackZero : carry a (A-i) = 0 := by omega
    have hPreviousFour : a i = 4 := by omega
    have hNextRoom := next_room_of_zero_low a A (i+1) hag hroom hLowNextZero
    exact Or.inl ⟨hk4,hPreviousFour,haNine,hLowZero,hPreviousBackZero,
      hBackOne,hLowNextZero,hBackNextOne,hNextRoom⟩
  · rcases h5 with hNine | hEighteen
    · obtain ⟨hk5,haNine,hLowZero,hBackZero,hLowNextZero,hBackNextZero⟩ := hNine
      have hPreviousBackZero : carry a (A-i) = 0 := by omega
      have hPreviousFive : a i = 5 := by omega
      have hNextRoom := next_room_of_zero_low a A (i+1) hag hroom hLowNextZero
      exact Or.inr (Or.inl ⟨hk5,hPreviousFive,haNine,hLowZero,hPreviousBackZero,
        hBackZero,hLowNextZero,hBackNextZero,hNextRoom⟩)
    · obtain ⟨hk5,haEighteen,hBackOne,hLowNextOne⟩ := hEighteen
      have hPrevious : a i = 5+9*carry a (i+1) := by omega
      exact Or.inr (Or.inr ⟨hk5,haEighteen,hBackOne,hLowNextOne,hPrevious⟩)

theorem same_rows_nine_run_or_first_four_with_phase
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E = A+1) (hEL : L = E+1)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae : ∀ j, j < E → nextColumns a A j = e j)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hstate : NineRunState a e u A E L i k) (n : Nat) :
    i+n < A →
    ((∃ j, j < n ∧
      NineRunState a e u A E L (i+j) (alternatingPhase k j) ∧
      u (i+j+1) = 4 ∧
      (∀ r, r < j → u (i+r+1) = 9) ∧
      (∀ r, r ≤ j → OutgoingNineProfile u L (i+r+1))) ∨
    (NineRunState a e u A E L (i+n) (alternatingPhase k n) ∧
      (∀ r, r < n → u (i+r+1) = 9) ∧
      (∀ r, r < n → OutgoingNineProfile u L (i+r+1)))) ∧
    (∀ j, j < n →
      NineRunState a e u A E L (i+j) (alternatingPhase k j) →
      u (i+j+1) = 4 →
      OutgoingNineProfile u L (i+j+1) ∧
      FirstFourPhaseProfile a e A E (i+j) (alternatingPhase k j)) := by
  intro hroom
  have hparent := same_rows_nine_run_or_first_four a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hstate n hroom
  refine ⟨hparent,?_⟩
  intro j hj hStateJ hFour
  have hroomJ : (i+j)+1 < A := by omega
  have hphase := same_rows_first_four_phase a e u A E L (i+j)
    (alternatingPhase k j) ha he hu hAE hEL hag heg hae heu
    hU0 hT0 hR0 hroomJ hStateJ hFour
  exact hphase.2

end P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_first_four_phase
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_nine_run_or_first_four_with_phase

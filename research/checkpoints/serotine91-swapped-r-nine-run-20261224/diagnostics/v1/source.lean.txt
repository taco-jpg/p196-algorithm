import P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport
import P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix

/-!
A SAME-row run with the modified R cuts (low 1, reflected 0).
The first exit can be U=4 or U=5.  The odd-center Q=1 family
is retained with its exact three preceding F-growth profiles.
No global realization or blanket center exclusion is asserted.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def IncomingNineState (a e : Nat → Nat) (A E i k : Nat) : Prop :=
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1

def SwappedRNineState (a e u : Nat → Nat) (A E L i k : Nat) : Prop :=
  IncomingNineState a e A E i k ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0

def alternatingPhase (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => 9-alternatingPhase k n

def SwappedRStepProfile (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))

def FourIncomingProfile (a e : Nat → Nat) (A E i k : Nat) : Prop :=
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

def FiveIncomingProfile (a e : Nat → Nat) (A E i k : Nat) : Prop :=
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1

def SwappedRFrame (a e u : Nat → Nat) (A E L i k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  SwappedRNineState a e u A E L i k ∧ OrdinaryNinePorts Q L i ∧ Q i=9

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
private theorem middle_phase_of_nine (x k l b c : Nat)
    (hk : k = 4 ∨ k = 5) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hbalance : x+b = (9-k)+10*l) :
    l = b ∧ x = (9-k)+9*b := by
  have hkBounds : 4 ≤ 9-k ∧ 9-k ≤ 5 := by
    rcases hk with h4 | h5 <;> omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · rw [hb0] at hback hbalance ⊢
    have hx : x ≤ 9 := by omega
    have hl : l = 0 := by omega
    exact ⟨hl,by omega⟩
  · rw [hb1] at hback hbalance ⊢
    have hx : 9 ≤ x ∧ x ≤ 19 := by omega
    have hl : l = 1 := by omega
    exact ⟨hl,by omega⟩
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

private theorem first_five_scalar (x k b c p d : Nat)
    (hk : k=4 ∨ k=5)
    (_hx : x≤18) (_hb : b≤1) (_hc : c≤1) (_hd : d≤1)
    (_hback : c=(x+d)/10) (_hlow : p=(x+b)/10)
    (_hbalance : x+k+c=15+10*p) :
    k=5 ∧ x=9 ∧ b=0 ∧ c=1 ∧ p=0 ∧ d=1 := by
  rcases hk with hk4 | hk5
  · omega
  · have hp0 : p=0 := by omega
    have hc1 : c=1 := by
      by_cases hc0 : c=0
      · have hx10 : x=10 := by omega
        have hWrong : 0=(10+d)/10 := by simpa only [hc0,hx10] using _hback
        omega
      · omega
    have hx9 : x=9 := by omega
    have hb0 : b=0 := by
      rw [hx9,hp0] at _hlow
      omega
    have hd1 : d=1 := by
      rw [hx9,hc1] at _hback
      omega
    exact ⟨hk5,hx9,hb0,hc1,hp0,hd1⟩

private theorem incoming_nine_step
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hroom : i+1<A) (hstate : IncomingNineState a e A E i k) :
    9≤e (i+1) ∧ e (i+1)≤k+10 ∧
    (u (i+1)≤5 ∨ u (i+1)=9) ∧
    (u (i+1)=9 → IncomingNineState a e A E (i+1) (9-k)) ∧
    (u (i+1)=4 → FourIncomingProfile a e A E i k) ∧
    (u (i+1)=5 → FiveIncomingProfile a e A E i k) := by
  obtain ⟨hk,haPrevious,haLow,hePrevious,heLow,heBackPrevious,heBack⟩ := hstate
  have hiE : i+1<E := by omega
  have hiL : i+1<L := by omega
  have hprev : (i+1)-1=i := by omega
  have haOut := output_bounded a (i+1)
  have haLowBound := carry_bounded a A ha.2.2.1 (i+1) (by omega)
  have haBack := carry_bounded a A ha.2.2.1 (A-(i+1)) (Nat.sub_le A (i+1))
  have haNextLow := carry_bounded a A ha.2.2.1 ((i+1)+1) (by omega)
  have haNextBack := carry_bounded a A ha.2.2.1 (A-((i+1)+1)) (Nat.sub_le A ((i+1)+1))
  have heBalance := growth_identity a A (i+1) ha hag (by omega) hroom
  rw [hprev,hae (i+1) hiE,haPrevious] at heBalance
  have hkUpper : k≤5 := by rcases hk with h4 | h5 <;> omega
  have heUpper : e (i+1)≤k+10 := by omega
  have heUpper15 : e (i+1)≤15 := by omega
  have heReflection := back_equation e E (i+1) he hiE
  rw [heBack] at heReflection
  have heBackNext := carry_bounded e E he.2.2.1 (E-((i+1)+1)) (Nat.sub_le E ((i+1)+1))
  have heLower : 9≤e (i+1) := by omega
  have huBalance := growth_identity e E (i+1) he heg (by omega) hiE
  rw [hprev,heu (i+1) hiL,heBackPrevious,hePrevious,heBack] at huBalance
  have huOutput : u (i+1)=output e (i+1) := by omega
  have heColumn := column_equation e (i+1)
  change output e (i+1)+10*carry e ((i+1)+1)=e (i+1)+carry e (i+1) at heColumn
  rw [heLow,Nat.add_zero] at heColumn
  have heOut := output_bounded e (i+1)
  have huCases : u (i+1)≤5 ∨ u (i+1)=9 := by
    by_cases hz : carry e ((i+1)+1)=0
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have haColumn := column_equation a (i+1)
  change output a (i+1)+10*carry a ((i+1)+1)=a (i+1)+carry a (i+1) at haColumn
  rw [haLow] at haColumn
  have haReflection := back_equation a A (i+1) ha hroom
  have haLowEquation : carry a ((i+1)+1)=(a (i+1)+carry a (i+1))/10 := by rfl
  refine ⟨heLower,heUpper,huCases,?_,?_,?_⟩
  · intro huNine
    have heNine : e (i+1)=9 := by omega
    have heLowNext : carry e ((i+1)+1)=0 := by omega
    have heBackNextOne : carry e (E-((i+1)+1))=1 := by omega
    have hBalance : a (i+1)+carry a (A-(i+1))=(9-k)+10*carry a ((i+1)+1) := by omega
    have hphase := middle_phase_of_nine (a (i+1)) k
      (carry a ((i+1)+1)) (carry a (A-(i+1))) (carry a (A-((i+1)+1)))
      hk haBack haNextBack haReflection hBalance
    have hkNext : 9-k=4 ∨ 9-k=5 := by
      rcases hk with h4 | h5
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    exact ⟨hkNext,hphase.2,hphase.1,heNine,heLowNext,heBack,heBackNextOne⟩
  · intro huFour
    have heFourteen : e (i+1)=14 := by omega
    have heLowNext : carry e ((i+1)+1)=1 := by omega
    have hBalance : a (i+1)+k+carry a (A-(i+1))=14+10*carry a ((i+1)+1) := by omega
    have hcases := first_four_scalar (a (i+1)) k (carry a (i+1))
      (carry a (A-(i+1))) (carry a ((i+1)+1)) (carry a (A-((i+1)+1)))
      hk (ha.2.2.1 (i+1) hroom) haLowBound haBack haNextBack
      haReflection haLowEquation hBalance
    refine ⟨heFourteen,heLowNext,heBack,heBackNext,haLowBound,haBack,haNextLow,haNextBack,?_⟩
    rcases hcases with h4 | h5
    · obtain ⟨hk4,haNine,hLowZero,hBackOne,hLowNextZero,hBackNextOne⟩ := h4
      have hPreviousBackZero : carry a (A-i)=0 := by omega
      have hPreviousFour : a i=4 := by omega
      have hNextRoom := next_room_of_zero_low a A (i+1) hag hroom hLowNextZero
      exact Or.inl ⟨hk4,hPreviousFour,haNine,hLowZero,hPreviousBackZero,
        hBackOne,hLowNextZero,hBackNextOne,hNextRoom⟩
    · rcases h5 with hNine | hEighteen
      · obtain ⟨hk5,haNine,hLowZero,hBackZero,hLowNextZero,hBackNextZero⟩ := hNine
        have hPreviousBackZero : carry a (A-i)=0 := by omega
        have hPreviousFive : a i=5 := by omega
        have hNextRoom := next_room_of_zero_low a A (i+1) hag hroom hLowNextZero
        exact Or.inr (Or.inl ⟨hk5,hPreviousFive,haNine,hLowZero,hPreviousBackZero,
          hBackZero,hLowNextZero,hBackNextZero,hNextRoom⟩)
      · obtain ⟨hk5,haEighteen,hBackOne,hLowNextOne⟩ := hEighteen
        have hPrevious : a i=5+9*carry a (i+1) := by omega
        exact Or.inr (Or.inr ⟨hk5,haEighteen,hBackOne,hLowNextOne,hPrevious⟩)
  · intro huFive
    have heFifteen : e (i+1)=15 := by omega
    have heLowNext : carry e ((i+1)+1)=1 := by omega
    have hBalance : a (i+1)+k+carry a (A-(i+1))=15+10*carry a ((i+1)+1) := by omega
    obtain ⟨hk5,haNine,hLowZero,hBackOne,hLowNextZero,hBackNextOne⟩ :=
      first_five_scalar (a (i+1)) k (carry a (i+1))
        (carry a (A-(i+1))) (carry a ((i+1)+1)) (carry a (A-((i+1)+1)))
        hk (ha.2.2.1 (i+1) hroom) haLowBound haBack haNextBack
        haReflection haLowEquation hBalance
    have hPreviousBackZero : carry a (A-i)=0 := by omega
    have hPreviousFive : a i=5 := by omega
    exact ⟨hk5,hPreviousFive,hLowZero,hPreviousBackZero,haNine,hBackOne,
      hLowNextZero,hBackNextOne,heFifteen,heLowNext,heBack⟩

private theorem physical_swapped_r_profile
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hui : u i≤5 ∨ u i=9)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=0 ∨ Q i=1 ∨ Q i=2 ∨ Q i=4 ∨ Q i=9) :
    SwappedRStepProfile u L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry R i=1 at hRL
  change carry R (L-i)=0 at hRB
  change Q i=0 ∨ Q i=1 ∨ Q i=2 ∨ Q i=4 ∨ Q i=9 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have h := ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport
    u L i hu hi hU0 hT0 hUL hUB hTL hTB hui
  obtain ⟨hEta,hTheta,hPhi,hCases,hNine,hFour0,hFour1,hFive⟩ := h
  change eta≤1 at hEta
  change theta≤1 at hTheta
  change phi≤1 at hPhi
  have hIndex : L-1-i=L-(i+1) := by omega
  have hEmit := folded_emission_no_overflow R L i hi hR.2.2.2.1 hR0
  rw [hIndex] at hEmit
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hEmit
  rw [hRL] at hEmit
  refine ⟨hEta,hTheta,hPhi,hCases,?_⟩
  rcases hCases with hFour | hFiveValue | hNineValue
  · by_cases heta0 : eta=0
    · obtain ⟨ht9,hr9,htheta1,hEq,hULNext,hTLNext⟩ := hFour0 hFour heta0
      change R i=9 at hr9
      change carry R (L-i)=phi at hEq
      have hphi0 : phi=0 := hEq.symm.trans hRB
      have hq9 : Q i=9 := by omega
      have hRLNext : carry R (i+1)=1 := by
        change (R i+carry R i)/10=1
        rw [hr9,hRL]
      exact Or.inl ⟨hFour,ht9,hr9,hq9,heta0,htheta1,hphi0,hULNext,hTLNext,hRLNext⟩
    · have heta1 : eta=1 := by omega
      obtain ⟨ht10,hrTheta,_hBack,hULNext,hTLNext⟩ := hFour1 hFour heta1
      change R i=theta at hrTheta
      have hQLinear : Q i=2*theta+1+phi := by omega
      have hBits : (theta=0 ∧ phi=0) ∨ (theta=0 ∧ phi=1) ∨ (theta=1 ∧ phi=1) := by
        rcases hCover with h0 | h1 | h2 | h4 | h9 <;> omega
      have hRLNext : carry R (i+1)=0 := by
        change (R i+carry R i)/10=0
        rw [hRL]
        omega
      rcases hBits with h00 | h01 | h11
      · have hr0 : R i=0 := by omega
        have hq1 : Q i=1 := by omega
        exact Or.inr (Or.inl ⟨hFour,ht10,hr0,hq1,heta1,h00.1,h00.2,hULNext,hTLNext,hRLNext⟩)
      · have hr0 : R i=0 := by omega
        have hq2 : Q i=2 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hFour,ht10,hr0,hq2,heta1,h01.1,h01.2,hULNext,hTLNext,hRLNext⟩))
      · have hr1 : R i=1 := by omega
        have hq4 : Q i=4 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hFour,ht10,hr1,hq4,heta1,h11.1,h11.2,hULNext,hTLNext,hRLNext⟩)))
  · obtain ⟨ht,hr,hrBound,_hBack,hULNext,hTLNext⟩ := hFive hFiveValue
    change T i=11+eta at ht
    change R i=2+2*eta+theta at hr
    have hQLinear : Q i=5+4*eta+2*theta+phi := by omega
    have heta1 : eta=1 := by
      rcases hCover with h0 | h1 | h2 | h4 | h9 <;> omega
    have htheta0 : theta=0 := by
      rcases hCover with h0 | h1 | h2 | h4 | h9 <;> omega
    have hphi0 : phi=0 := by
      rcases hCover with h0 | h1 | h2 | h4 | h9 <;> omega
    have ht12 : T i=12 := by omega
    have hr4 : R i=4 := by omega
    have hq9 : Q i=9 := by omega
    have hRLNext : carry R (i+1)=0 := by
      change (R i+carry R i)/10=0
      rw [hr4,hRL]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hFiveValue,ht12,hr4,hq9,heta1,htheta0,hphi0,hULNext,hTLNext,hRLNext⟩))))
  · obtain ⟨heta0,ht9,htheta1,hr9,hEq,hULNext,hTLNext⟩ := hNine hNineValue
    change R i=9 at hr9
    change carry R (L-i)=phi at hEq
    have hphi0 : phi=0 := hEq.symm.trans hRB
    have hq9 : Q i=9 := by omega
    have hRLNext : carry R (i+1)=1 := by
      change (R i+carry R i)/10=1
      rw [hr9,hRL]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hNineValue,ht9,hr9,hq9,heta0,htheta1,hphi0,hULNext,hTLNext,hRLNext⟩))))

private theorem swapped_profile_nine
    (u : Nat → Nat) (L i : Nat)
    (h : SwappedRStepProfile u L i) (hNine : u i=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
    carry T (i+1)=0 ∧ carry T (L-(i+1))=1 ∧
    carry R (i+1)=1 ∧ carry R (L-(i+1))=0 ∧ Q i=9 := by
  rcases h.2.2.2.2 with h0 | h1 | h2 | h3 | h4 | h5
  · have hz := h0.1
    omega
  · have hz := h1.1
    omega
  · have hz := h2.1
    omega
  · have hz := h3.1
    omega
  · have hz := h4.1
    omega
  · obtain ⟨_hu,_ht,_hr,hq,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h5
    exact ⟨hUL,hUB,hTL,hTB,hRL,hRB,hq⟩

private theorem swapped_profile_five
    (u : Nat → Nat) (L i : Nat)
    (h : SwappedRStepProfile u L i) (hFive : u i=5) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (i+1)=0 ∧ carry u (L-(i+1))=1 ∧
    carry T (i+1)=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (i+1)=0 ∧ carry R (L-(i+1))=0 ∧ Q i=9 := by
  rcases h.2.2.2.2 with h0 | h1 | h2 | h3 | h4 | h5
  · have hz := h0.1
    omega
  · have hz := h1.1
    omega
  · have hz := h2.1
    omega
  · have hz := h3.1
    omega
  · obtain ⟨_hu,_ht,_hr,hq,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h4
    exact ⟨hUL,hUB,hTL,hTB,hRL,hRB,hq⟩
  · have hz := h5.1
    omega

def SwappedRPoint (a e u : Nat → Nat) (A E L i k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  SwappedRStepProfile u L (i+1) ∧
  OrdinaryNinePorts Q L (i+1) ∧ OrdinaryNineStepProfile Q L (i+1) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → FourIncomingProfile a e A E i k) ∧
  (u (i+1)=5 → FiveIncomingProfile a e A E i k) ∧
  (u (i+1)=9 → SwappedRFrame a e u A E L (i+1) (9-k))

theorem same_rows_swapped_r_step
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9)
    (hi0 : 1≤i)
    (hroom : i+1<A)
    (hframe : SwappedRFrame a e u A E L i k) :
    SwappedRPoint a e u A E L i k := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry (nextColumns Q L) (L+1)=0 at hS0
  change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0
  change (∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9) at hSmall
  obtain ⟨hstate,hPorts,hQNine⟩ := hframe
  obtain ⟨hIncoming,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hstate
  have hIncomingStep := incoming_nine_step a e u A E L i k
    ha he hAE hEL hag heg hae heu hroom hIncoming
  obtain ⟨heLower,heUpper,huCover,hNineIncoming,hFourIncoming,hFiveIncoming⟩ := hIncomingStep
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hQ : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hR
  have hNext := ordinary_nine_prefix_boundary Q L i hQ hi0 hQg hS0 hZ0 hSmall
    hPorts 1 (by omega) (by
      intro j hji hj
      have hjiEq : j=i := by omega
      subst j
      exact hQNine)
  have hProfile := physical_swapped_r_profile u L (i+1) hu (by omega)
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB huCover hNext.2.1
  refine ⟨hProfile,hNext.1,hNext.2,heLower,heUpper,hFourIncoming,hFiveIncoming,?_⟩
  intro huNine
  obtain ⟨hULnext,hUBnext,hTLnext,hTBnext,hRLnext,hRBnext,hQNext⟩ :=
    swapped_profile_nine u L (i+1) hProfile huNine
  exact ⟨⟨hNineIncoming huNine,hULnext,hUBnext,hTLnext,hTBnext,hRLnext,hRBnext⟩,
    hNext.1,hQNext⟩

private theorem run_or_first_exit
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9)
    (hi0 : 1≤i)
    (hframe : SwappedRFrame a e u A E L i k) (n : Nat) :
    i+n<A →
    (∃ r, r<n ∧
      SwappedRFrame a e u A E L (i+r) (alternatingPhase k r) ∧
      (u (i+r+1)=4 ∨ u (i+r+1)=5) ∧
      (∀ j, j<r → u (i+j+1)=9) ∧
      (∀ j, j≤r → SwappedRPoint a e u A E L (i+j) (alternatingPhase k j))) ∨
    (SwappedRFrame a e u A E L (i+n) (alternatingPhase k n) ∧
      (∀ j, j<n → u (i+j+1)=9) ∧
      (∀ j, j<n → SwappedRPoint a e u A E L (i+j) (alternatingPhase k j))) := by
  induction n with
  | zero =>
      intro _hroom
      refine Or.inr ⟨?_,?_,?_⟩
      · simpa only [Nat.add_zero,alternatingPhase] using hframe
      · intro j hj
        omega
      · intro j hj
        omega
  | succ n ih =>
      intro hroom
      rcases ih (by omega) with hExit | hRun
      · obtain ⟨r,hrn,hFrameR,hExitR,hBefore,hPoints⟩ := hExit
        exact Or.inl ⟨r,by omega,hFrameR,hExitR,hBefore,hPoints⟩
      · obtain ⟨hFrameN,hBefore,hPoints⟩ := hRun
        have hStep := same_rows_swapped_r_step a e u A E L (i+n)
          (alternatingPhase k n) ha he hu hAE hEL hag heg hae heu
          hU0 hT0 hR0 hQg hS0 hZ0 hSmall (by omega) (by omega) hFrameN
        have hPointsNext :
            ∀ j, j≤n → SwappedRPoint a e u A E L (i+j) (alternatingPhase k j) := by
          intro j hj
          by_cases hjn : j<n
          · exact hPoints j hjn
          · have hEq : j=n := by omega
            subst j
            exact hStep
        have hCover : u (i+n+1)=4 ∨ u (i+n+1)=5 ∨ u (i+n+1)=9 :=
          hStep.1.2.2.2.1
        rcases hCover with hFour | hFive | hNine
        · exact Or.inl ⟨n,by omega,hFrameN,Or.inl hFour,hBefore,hPointsNext⟩
        · exact Or.inl ⟨n,by omega,hFrameN,Or.inr hFive,hBefore,hPointsNext⟩
        · obtain ⟨_hProfile,_hPorts,_hOrdinary,_hLow,_hHigh,_hFour,_hFive,hContinue⟩ := hStep
          refine Or.inr ⟨?_,?_,?_⟩
          · simpa only [Nat.add_assoc,alternatingPhase] using hContinue hNine
          · intro j hj
            by_cases hjn : j<n
            · exact hBefore j hjn
            · have hEq : j=n := by omega
              subst j
              exact hNine
          · intro j hj
            exact hPointsNext j (by omega)

private theorem state_not_at_center
    (a e u : Nat → Nat) (A E L i k : Nat)
    (hAE : E=A+1) (hEL : L=E+1)
    (hstate : SwappedRNineState a e u A E L i k) :
    i≠A/2 := by
  intro hCenter
  obtain ⟨hIncoming,_hUL,_hUB,_hTL,_hTB,hRL,hRB⟩ := hstate
  obtain ⟨_hk,_ha,_hAL,_he,hELow,_hEBack,hEBackNext⟩ := hIncoming
  have hParity : A=2*i ∨ A=2*i+1 := by omega
  rcases hParity with hEven | hOdd
  · have hIndex : L-(i+1)=i+1 := by omega
    rw [hIndex] at hRB
    omega
  · have hIndex : E-(i+1)=i+1 := by omega
    rw [hIndex] at hEBackNext
    omega

def OddCenterExitProfile (f a e u : Nat → Nat)
    (F A E L i k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))

private theorem even_center_profile_impossible
    (u : Nat → Nat) (L v : Nat) (hL : L=2*v+2)
    (h : SwappedRStepProfile u L v) : False := by
  have hIndex : L-(v+1)=v+1 := by omega
  rcases h.2.2.2.2 with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨_hU,_hT,_hR,_hQ,_hUB,hTB,_hRB,_hUL,hTL,_hRL⟩ := h0
    rw [hIndex] at hTB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,_hTB,_hRB,hUL,_hTL,_hRL⟩ := h1
    rw [hIndex] at hUB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,_hTB,_hRB,hUL,_hTL,_hRL⟩ := h2
    rw [hIndex] at hUB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,_hTB,_hRB,hUL,_hTL,_hRL⟩ := h3
    rw [hIndex] at hUB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,_hTB,_hRB,hUL,_hTL,_hRL⟩ := h4
    rw [hIndex] at hUB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,_hUB,_hTB,hRB,_hUL,_hTL,hRL⟩ := h5
    rw [hIndex] at hRB
    omega

private theorem incoming_center_f_scalar
    (m c d y ell b beta aPrevious : Nat)
    (hm : m≤18) (hy : y≤18)
    (hc : c≤1) (hd : d≤1) (hell : ell≤1)
    (hb : b≤1) (_hbeta : beta≤1)
    (hcEquation : c=(m+d)/10)
    (hCenterDigit : (m+c)%10=9)
    (hdEquation : d=(y+ell)/10)
    (hbEquation : b=(m+c)/10)
    (hbetaEquation : beta=(y+b)/10)
    (hPrevious : aPrevious=5 ∨ aPrevious=14)
    (hGrowth : aPrevious+10*beta=(m+d)%10+y+b) :
    aPrevious=14 ∧
    ((m=9 ∧ y=5 ∧ d=0 ∧ c=0) ∨
     (m=18 ∧ y=5 ∧ d=0 ∧ c=1) ∨
     (m=18 ∧ y=14 ∧ d=1 ∧ c=1)) := by
  have hCenterCases : (m=9 ∧ c=0 ∧ d=0 ∧ b=0) ∨
      (m=18 ∧ c=1 ∧ b=1) := by
    by_cases hc0 : c=0
    · exact Or.inl ⟨by omega,hc0,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  rcases hCenterCases with hNine | hEighteen
  · obtain ⟨hm9,hc0,hd0,hb0⟩ := hNine
    have hPrev14 : aPrevious=14 := by
      rcases hPrevious with h5 | h14
      · omega
      · exact h14
    exact ⟨hPrev14,Or.inl ⟨hm9,by omega,hd0,hc0⟩⟩
  · obtain ⟨hm18,hc1,hb1⟩ := hEighteen
    have hPrev14 : aPrevious=14 := by
      rcases hPrevious with h5 | h14
      · omega
      · exact h14
    have hdCases : d=0 ∨ d=1 := by omega
    rcases hdCases with hd0 | hd1
    · exact ⟨hPrev14,Or.inr (Or.inl ⟨hm18,by omega,hd0,hc1⟩)⟩
    · exact ⟨hPrev14,Or.inr (Or.inr ⟨hm18,by omega,hd1,hc1⟩)⟩

private theorem same_f_growth_center
    (f a : Nat → Nat) (F A i : Nat)
    (hf : Admissible F f) (hFA : A=F+1) (hF : F=2*(i+1))
    (hfg : carry f F=1) (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hi0 : 1≤i) (hA18 : a (i+1)=18) (hPrevious : a i=5 ∨ a i=14) :
    a i=14 ∧
    ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
     (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
     (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1)) := by
  have hiF : i<F := by omega
  have hvF : i+1<F := by omega
  have hiA : i<A := by omega
  have hvA : i+1<A := by omega
  have hMirrorIndex : F-1-(i+1)=i := by omega
  have hMirror : f (i+1)=f i := by
    have h := hf.2.2.2.1 (i+1) hvF
    rw [hMirrorIndex] at h
    exact h
  have hExt : extended f F (i+1)=(f i+carry f (i+1))%10 := by
    simp only [extended,if_pos hvF,output,hMirror]
  have hCenter0 := even_center_overflow f (i+1) (by simpa only [hF] using hfg)
  have hCenter : nextColumns f F (i+1)=2*extended f F (i+1) := by
    simpa only [← hF] using hCenter0
  rw [hfa (i+1) hvA,hA18,hExt] at hCenter
  have hDigit : (f i+carry f (i+1))%10=9 := by omega
  have hm := hf.2.2.1 i hiF
  have hy := hf.2.2.1 (i-1) (by omega)
  have hc := carry_bounded f F hf.2.2.1 (i+1) (by omega)
  have hd := carry_bounded f F hf.2.2.1 i (by omega)
  have hell := carry_bounded f F hf.2.2.1 (i-1) (by omega)
  have hb := carry_bounded f F hf.2.2.1 (F-i) (Nat.sub_le F i)
  have hbeta := carry_bounded f F hf.2.2.1 (F-(i-1)) (Nat.sub_le F (i-1))
  have hcEquation : carry f (i+1)=(f i+carry f i)/10 := by rfl
  have hIndex : (i-1)+1=i := by omega
  have hdEquation : carry f i=(f (i-1)+carry f (i-1))/10 := by
    have h : carry f ((i-1)+1)=(f (i-1)+carry f (i-1))/10 := by rfl
    simpa only [hIndex] using h
  have hbEquation := back_equation f F i hf hiF
  have hCenterIndex : F-(i+1)=i+1 := by omega
  rw [hCenterIndex] at hbEquation
  have hbetaEquation := back_equation f F (i-1) hf (by omega)
  rw [hIndex] at hbetaEquation
  have hGrowth := growth_identity f F i hf hfg (by omega) hiF
  rw [hfa i hiA] at hGrowth
  change a i+10*carry f (F-(i-1))=
    (f i+carry f i)%10+f (i-1)+carry f (F-i) at hGrowth
  obtain ⟨hA14,hCases⟩ := incoming_center_f_scalar (f i) (carry f (i+1))
    (carry f i) (f (i-1)) (carry f (i-1)) (carry f (F-i))
    (carry f (F-(i-1))) (a i) hm hy hc hd hell hb hbeta
    hcEquation hDigit hdEquation hbEquation hbetaEquation hPrevious hGrowth
  refine ⟨hA14,?_⟩
  rcases hCases with hNine | hEighteenFive | hEighteenFourteen
  · obtain ⟨hm9,hy5,hd0,hc0⟩ := hNine
    exact Or.inl ⟨hm9,hMirror.trans hm9,hy5,hd0,hc0⟩
  · obtain ⟨hm18,hy5,hd0,hc1⟩ := hEighteenFive
    exact Or.inr (Or.inl ⟨hm18,hMirror.trans hm18,hy5,hd0,hc1⟩)
  · obtain ⟨hm18,hy14,hd1,hc1⟩ := hEighteenFourteen
    exact Or.inr (Or.inr ⟨hm18,hMirror.trans hm18,hy14,hd1,hc1⟩)

private theorem center_exit_profile
    (f a e u : Nat → Nat) (F A E L i k : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hFA : A=F+1) (hAE : E=A+1) (hEL : L=E+1)
    (hfg : carry f F=1) (heg : carry e E=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hi0 : 1≤i) (hCenter : i+1=A/2)
    (hPoint : SwappedRPoint a e u A E L i k) :
    OddCenterExitProfile f a e u F A E L i k := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  obtain ⟨hProfile,_hPorts,_hOrdinary,_hELower,_hEUpper,
    hFourIncoming,hFiveIncoming,hContinue⟩ := hPoint
  have hParity : A=2*(i+1) ∨ A=2*(i+1)+1 := by omega
  have hA : A=2*(i+1)+1 := by
    rcases hParity with hEven | hOdd
    · exact False.elim (even_center_profile_impossible u L (i+1) (by omega) hProfile)
    · exact hOdd
  have hE : E=2*(i+1)+2 := by omega
  have hL : L=2*(i+1)+3 := by omega
  have hF : F=2*(i+1) := by omega
  have hvA : i+1<A := by omega
  have hAPairEven := ha.2.2.2.2 (i+1) hvA (by omega)
  have huFour : u (i+1)=4 := by
    rcases hProfile.2.2.2.1 with h4 | h5 | h9
    · exact h4
    · have hIncoming := hFiveIncoming h5
      have hA9 : a (i+1)=9 := hIncoming.2.2.2.2.1
      omega
    · have hNext := hContinue h9
      exact False.elim ((state_not_at_center a e u A E L (i+1) (9-k)
        hAE hEL hNext.1) hCenter)
  obtain ⟨hE14,hELow,_hEBack,_hEBackNext,hALowBound,_hABackBound,
    _hANextLowBound,_hANextBackBound,hFourCases⟩ := hFourIncoming huFour
  have hAPhase : k=5 ∧ a (i+1)=18 ∧ a i=5+9*carry a (i+1) := by
    rcases hFourCases with h4 | h5 | h18
    · have hA9 : a (i+1)=9 := h4.2.2.1
      omega
    · have hA9 : a (i+1)=9 := h5.2.2.1
      omega
    · obtain ⟨hk5,hA18,_hABack,_hALow,hPrev⟩ := h18
      exact ⟨hk5,hA18,hPrev⟩
  obtain ⟨hk5,hA18,hPrev⟩ := hAPhase
  have hPrevious : a i=5 ∨ a i=14 := by
    by_cases hLow0 : carry a (i+1)=0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨hA14,hFProfiles⟩ := same_f_growth_center f a F A i hf hFA hF
    hfg hfa hi0 hA18 hPrevious
  have hvNextE : (i+1)+1<E := by omega
  have hvNextL : (i+1)+1<L := by omega
  have hEMirrorIndex : E-1-((i+1)+1)=i+1 := by omega
  have hECenter : e ((i+1)+1)=14 := by
    have h := he.2.2.2.1 ((i+1)+1) hvNextE
    rw [hEMirrorIndex,hE14] at h
    exact h
  have hEForm : E=2*((i+1)+1) := by omega
  have hLForm : L=2*((i+1)+1)+1 := by omega
  have hExt : extended e E ((i+1)+1)=5 := by
    simp only [extended,if_pos hvNextE,output,hECenter,hELow]
  have hU10 : u ((i+1)+1)=10 := by
    have h0 := even_center_overflow e ((i+1)+1) (by simpa only [hEForm] using heg)
    have h : nextColumns e E ((i+1)+1)=2*extended e E ((i+1)+1) := by
      simpa only [← hEForm] using h0
    rw [heu ((i+1)+1) hvNextL,hExt] at h
    exact h
  have hTc : T ((i+1)+1)=2*((u ((i+1)+1)+carry u ((i+1)+1))%10) := by
    have h := odd_center_no_overflow u ((i+1)+1) (by simpa only [hLForm] using hU0)
    simpa only [← hLForm] using h
  have hRc : R ((i+1)+1)=2*((T ((i+1)+1)+carry T ((i+1)+1))%10) := by
    have h := odd_center_no_overflow T ((i+1)+1) (by simpa only [hLForm] using hT0)
    simpa only [← hLForm] using h
  have hQc : Q ((i+1)+1)=2*((R ((i+1)+1)+carry R ((i+1)+1))%10) := by
    have h := odd_center_no_overflow R ((i+1)+1) (by simpa only [hLForm] using hR0)
    simpa only [← hLForm] using h
  have hCenterIndex : L-((i+1)+1)=((i+1)+1)+1 := by omega
  have hCut (p : Nat → Nat) :
      carry p (L-((i+1)+1))=(p ((i+1)+1)+carry p ((i+1)+1))/10 := by
    rw [hCenterIndex]
    rfl
  rcases hProfile.2.2.2.2 with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,_hTB,_hRB,hUL,_hTL,_hRL⟩ := h0
    have hUCut := hCut u
    rw [hU10,hUL] at hUCut
    omega
  · obtain ⟨_hU,hT10,hRZero,hQOne,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h1
    have hTZero : T ((i+1)+1)=0 := by
      rw [hU10,hUL] at hTc
      exact hTc
    have hRTwo : R ((i+1)+1)=2 := by
      rw [hTZero,hTL] at hRc
      exact hRc
    have hQFour : Q ((i+1)+1)=4 := by
      rw [hRTwo,hRL] at hQc
      exact hQc
    exact ⟨hF,hA,hE,hL,hk5,hA14,hA18,hE14,hECenter,
      huFour,hT10,hRZero,hQOne,hU10,hTZero,hRTwo,hQFour,
      hUL,hUB,hTL,hTB,hRL,hRB,hFProfiles⟩
  · obtain ⟨_hU,_hT,_hR,_hQ,_hUB,_hTB,hRB,hUL,hTL,hRL⟩ := h2
    have hTZero : T ((i+1)+1)=0 := by
      rw [hU10,hUL] at hTc
      exact hTc
    have hRTwo : R ((i+1)+1)=2 := by
      rw [hTZero,hTL] at hRc
      exact hRc
    have hRCut := hCut R
    rw [hRTwo,hRL] at hRCut
    change carry R (L-((i+1)+1))=1 at hRB
    omega
  · obtain ⟨_hU,_hT,_hR,_hQ,_hUB,hTB,_hRB,hUL,hTL,_hRL⟩ := h3
    have hTZero : T ((i+1)+1)=0 := by
      rw [hU10,hUL] at hTc
      exact hTc
    have hTCut := hCut T
    rw [hTZero,hTL] at hTCut
    change carry T (L-((i+1)+1))=1 at hTB
    omega
  · have hU5 := h4.1
    omega
  · have hU9 := h5.1
    omega

theorem same_rows_swapped_r_first_exit
    (f : Nat → Nat) (F : Nat)
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9)
    (hi0 : 1≤i)
    (hf : Admissible F f) (hFA : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hBeforeCenter : i<A/2)
    (hframe : SwappedRFrame a e u A E L i k) :
    ∃ r, r<A/2-i ∧
      SwappedRFrame a e u A E L (i+r) (alternatingPhase k r) ∧
      (u (i+r+1)=4 ∨ u (i+r+1)=5) ∧
      (∀ j, j<r → u (i+j+1)=9) ∧
      (∀ j, j≤r → SwappedRPoint a e u A E L (i+j) (alternatingPhase k j)) ∧
      (i+r+1<A/2 ∨
        (i+r+1=A/2 ∧ OddCenterExitProfile f a e u F A E L (i+r) (alternatingPhase k r))) := by
  have hCenterRoom : A/2<A := by omega
  have hIndex : i+(A/2-i)=A/2 := by omega
  have hRun := run_or_first_exit a e u A E L i k ha he hu hAE hEL
    hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hi0 hframe (A/2-i) (by omega)
  rcases hRun with hExit | hAll
  · obtain ⟨r,hr,hFrameR,hExitR,hBefore,hPoints⟩ := hExit
    have hBoundary : i+r+1≤A/2 := by omega
    refine ⟨r,hr,hFrameR,hExitR,hBefore,hPoints,?_⟩
    by_cases hInterior : i+r+1<A/2
    · exact Or.inl hInterior
    · have hAt : (i+r)+1=A/2 := by omega
      have hTerminal := center_exit_profile f a e u F A E L (i+r) (alternatingPhase k r)
        hf ha he hFA hAE hEL hfg heg hfa heu hU0 hT0 hR0 (by omega) hAt (hPoints r (by omega))
      exact Or.inr ⟨hAt,hTerminal⟩
  · obtain ⟨hFrameCenter,_hBefore,_hPoints⟩ := hAll
    have hStateCenter := hFrameCenter.1
    rw [hIndex] at hStateCenter
    exact False.elim ((state_not_at_center a e u A E L (A/2)
      (alternatingPhase k (A/2-i)) hAE hEL hStateCenter) rfl)

private theorem five_next_scalar
    (x eta theta phi a b q : Nat)
    (he : eta ≤ 1) (ht : theta ≤ 1) (hp : phi ≤ 1)
    (hUBack : 1 = (x+eta)/10)
    (hT : a = x%10+(x+eta)%10)
    (hTBack : 0 = (a+theta)/10)
    (hR : b = (a+1)%10+(a+theta)%10)
    (hRBack : 0 = (b+phi)/10)
    (hQ : q = b%10+(b+phi)%10)
    (hCases : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    x=10 ∧ (q=2 ∨ q=4 ∨ q=9) ∧
    ((eta=0 ∧ a=0 ∧ phi=0 ∧ b=1+theta ∧ q=2+2*theta ∧
        (q=2 ∨ q=4)) ∨
     (eta=1 ∧ theta=1 ∧ phi=1 ∧ a=1 ∧ b=4 ∧ q=9)) := by
  have haBound : a ≤ 9 := by omega
  have hbBound : b ≤ 9 := by omega
  have hqBound : q ≤ 9 := by omega
  have hQLinear : q = 2*b+phi := by omega
  have hbSmall : b ≤ 4 := by omega
  have haNotNine : a ≠ 9 := by
    intro haNine
    have hthetaZero : theta = 0 := by omega
    have hbNine : b = 9 := by omega
    omega
  have haSmall : a ≤ 8 := by omega
  have hRLinear : b = 2*a+1+theta := by omega
  have haOne : a ≤ 1 := by omega
  have hxNotNine : x ≠ 9 := by
    intro hxNine
    have hetaOne : eta = 1 := by omega
    have haNine : a = 9 := by omega
    omega
  have hxTen : 10 ≤ x := by omega
  have hTLinear : a+20 = 2*x+eta := by omega
  have hx10 : x = 10 := by omega
  have haEta : a = eta := by omega
  have hProfile :
      (eta=0 ∧ a=0 ∧ phi=0 ∧ b=1+theta ∧ q=2+2*theta ∧
        (q=2 ∨ q=4)) ∨
      (eta=1 ∧ theta=1 ∧ phi=1 ∧ a=1 ∧ b=4 ∧ q=9) := by
    by_cases heZero : eta = 0
    · have haZero : a = 0 := by omega
      have hbEq : b = 1+theta := by omega
      have hqEq : q = 2+2*theta+phi := by omega
      have hpZero : phi = 0 := by omega
      have hqFinal : q = 2+2*theta := by omega
      exact Or.inl ⟨heZero,haZero,hpZero,hbEq,hqFinal,by omega⟩
    · have heOne : eta = 1 := by omega
      have haOneEq : a = 1 := by omega
      have hbEq : b = 3+theta := by omega
      have hqEq : q = 6+2*theta+phi := by omega
      have htOne : theta = 1 := by omega
      have hpOne : phi = 1 := by omega
      have hbFour : b = 4 := by omega
      have hqNine : q = 9 := by omega
      exact Or.inr ⟨heOne,htOne,hpOne,haOneEq,hbFour,hqNine⟩
  have hqRefined : q=2 ∨ q=4 ∨ q=9 := by
    rcases hProfile with hzero | hone
    · exact Or.elim hzero.2.2.2.2.2 (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr hone.2.2.2.2.2)
  exact ⟨hx10,hqRefined,hProfile⟩


private theorem physical_five_exit_next_at
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hiLt : i < L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULAt : carry u i = 0) (hUBAt : carry u (L-i) = 1)
    (hTLAt : carry (nextColumns u L) i = 1)
    (hTBAt : carry (nextColumns u L) (L-i) = 0)
    (hRLAt : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRBAt : carry (nextColumns (nextColumns u L) L) (L-i) = 0)
    (hQCases :
      nextColumns (nextColumns (nextColumns u L) L) L i = 0 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i = 1 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i = 2 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i = 4 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    u i = 10 ∧ (Q i = 2 ∨ Q i = 4 ∨ Q i = 9) ∧
    carry u (i+1) = 1 ∧ carry T (i+1) = 0 ∧ carry R (i+1) = 0 ∧
    ((eta = 0 ∧ T i = 0 ∧ phi = 0 ∧ R i = 1+theta ∧
        Q i = 2+2*theta ∧ (Q i = 2 ∨ Q i = 4)) ∨
     (eta = 1 ∧ theta = 1 ∧ phi = 1 ∧ T i = 1 ∧ R i = 4 ∧ Q i = 9)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have htNG : carry T L = 0 := hcT
  have hrNG : carry R L = 0 := hcR
  have hTL : carry T i = 1 := hTLAt
  have hTB : carry T (L-i) = 0 := hTBAt
  have hRL : carry R i = 0 := hRLAt
  have hRB : carry R (L-i) = 0 := hRBAt
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hcU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,htNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hIndex : L-1-i = L-(i+1) := by omega
  have hUBack := (folded_carry_transition u L i hiLt hu.2.2.2.1).2
  rw [hIndex] at hUBack
  change carry u (L-i) = (u i+carry u (L-(i+1)))/10 at hUBack
  rw [hUBAt] at hUBack
  have hTBack := (folded_carry_transition T L i hiLt hTAdm.2.2.2.1).2
  rw [hIndex] at hTBack
  change carry T (L-i) = (T i+carry T (L-(i+1)))/10 at hTBack
  rw [hTB] at hTBack
  have hRBack := (folded_carry_transition R L i hiLt hRAdm.2.2.2.1).2
  rw [hIndex] at hRBack
  change carry R (L-i) = (R i+carry R (L-(i+1)))/10 at hRBack
  rw [hRB] at hRBack
  have hT := folded_emission_no_overflow u L i hiLt hu.2.2.2.1 hcU
  rw [hIndex] at hT
  change T i = (u i+carry u i)%10+(u i+carry u (L-(i+1)))%10 at hT
  rw [hULAt,Nat.add_zero] at hT
  have hR := folded_emission_no_overflow T L i hiLt hTAdm.2.2.2.1 htNG
  rw [hIndex] at hR
  change R i = (T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at hR
  rw [hTL] at hR
  have hQ := folded_emission_no_overflow R L i hiLt hRAdm.2.2.2.1 hrNG
  rw [hIndex] at hQ
  change Q i = (R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hQ
  rw [hRL,Nat.add_zero] at hQ
  obtain ⟨hUAt,hCases,hProfile⟩ := five_next_scalar
    (u i) (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    (T i) (R i) (Q i) hEta hTheta hPhi hUBack hT hTBack hR hRBack hQ hQCases
  have hTBound : T i ≤ 1 := by
    rcases hProfile with hzero | hone
    · have h := hzero.2.1
      omega
    · have h := hone.2.2.2.1
      omega
  have hRBound : R i ≤ 4 := by
    rcases hProfile with hzero | hone
    · have h := hzero.2.2.2.1
      omega
    · have h := hone.2.2.2.2.1
      omega
  have hULNext : carry u (i+1) = 1 := by
    change (u i+carry u i)/10 = 1
    rw [hUAt,hULAt]
  have hTLNext : carry T (i+1) = 0 := by
    change (T i+carry T i)/10 = 0
    rw [hTL]
    omega
  have hRLNext : carry R (i+1) = 0 := by
    change (R i+carry R i)/10 = 0
    rw [hRL,Nat.add_zero]
    omega
  exact ⟨hUAt,hCases,hULNext,hTLNext,hRLNext,hProfile⟩

def FiveFollowingProfile (a e u : Nat → Nat) (A E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let eta := carry u (L-(j+1))
  let theta := carry T (L-(j+1))
  let phi := carry R (L-(j+1))
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  OrdinaryNinePorts Q L j ∧ OrdinaryNineStepProfile Q L j ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))

theorem same_rows_swapped_r_five_following
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9)
    (hroom : (i+1)+1<A)
    (hPoint : SwappedRPoint a e u A E L i k)
    (hFive : u (i+1)=5) :
    FiveFollowingProfile a e u A E L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry (nextColumns Q L) (L+1)=0 at hS0
  change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0
  change (∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9) at hSmall
  obtain ⟨hProfile,hPorts,_hOrdinary,_hELower,_hEUpper,_hFour,hFiveIncoming,_hNine⟩ := hPoint
  obtain ⟨_hk,_hAPrev,_hALowPrev,_hABackPrev,hANine,hABack,
    hALow,hABackNext,hEFifteen,hELow,hEBack⟩ := hFiveIncoming hFive
  obtain ⟨hUL,hUB,hTL,hTB,hRL,hRB,hQNine⟩ :=
    swapped_profile_five u L (i+1) hProfile hFive
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hQ : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hR
  have hNext := ordinary_nine_prefix_boundary Q L (i+1) hQ (by omega)
    hQg hS0 hZ0 hSmall hPorts 1 (by omega) (by
      intro j hji hj
      have hEq : j=i+1 := by omega
      subst j
      exact hQNine)
  obtain ⟨hU10,hQCover,hULNext,hTLNext,hRLNext,hOutput⟩ :=
    physical_five_exit_next_at u L ((i+1)+1) hu (by omega)
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hNext.2.1
  have hjE : (i+1)+1<E := by omega
  have hjL : (i+1)+1<L := by omega
  have hPrevious : ((i+1)+1)-1=i+1 := by omega
  have hAGrowth := growth_identity a A ((i+1)+1) ha hag (by omega) hroom
  rw [hPrevious,hae ((i+1)+1) hjE,hABack,hANine,hABackNext] at hAGrowth
  have hEOutput : e ((i+1)+1)=output a ((i+1)+1) := by omega
  have hAOut := output_bounded a ((i+1)+1)
  have hEBound : e ((i+1)+1)≤9 := by omega
  have hEGrowth := growth_identity e E ((i+1)+1) he heg (by omega) hjE
  rw [hPrevious,heu ((i+1)+1) hjL,hEBack,hEFifteen,hU10] at hEGrowth
  have hEReflection := back_equation e E ((i+1)+1) he hjE
  have _hEBoundBit := carry_bounded e E he.2.2.1 (E-((i+1)+1)) (Nat.sub_le E ((i+1)+1))
  have hENextBound := carry_bounded e E he.2.2.1 (E-(((i+1)+1)+1)) (Nat.sub_le E (((i+1)+1)+1))
  have hEOut : output e ((i+1)+1)=(e ((i+1)+1)+1)%10 := by
    simp only [output,hELow]
  have hEBackZero : carry e (E-((i+1)+1))=0 := by
    by_cases hz : carry e (E-((i+1)+1))=0
    · exact hz
    · have hE9 : e ((i+1)+1)=9 := by omega
      rw [hE9] at hEOut
      omega
  have hEFour : e ((i+1)+1)=4 := by omega
  have hELowNext : carry e (((i+1)+1)+1)=0 := by
    change (e ((i+1)+1)+carry e ((i+1)+1))/10=0
    rw [hEFour,hELow]
  have hAReflection := back_equation a A ((i+1)+1) ha hroom
  rw [hABackNext] at hAReflection
  have hAHigh := carry_bounded a A ha.2.2.1 (A-(((i+1)+1)+1)) (Nat.sub_le A (((i+1)+1)+1))
  have hABound := ha.2.2.1 ((i+1)+1) hroom
  have hAOutEq : output a ((i+1)+1)=a ((i+1)+1)%10 := by
    simp only [output,hALow,Nat.add_zero]
  have hAFourteen : a ((i+1)+1)=14 := by omega
  have hALowNext : carry a (((i+1)+1)+1)=1 := by
    change (a ((i+1)+1)+carry a ((i+1)+1))/10=1
    rw [hAFourteen,hALow]
  exact ⟨hAFourteen,hEFour,hU10,hALow,hABackNext,hALowNext,hELowNext,hEBackZero,
    hNext.1,hNext.2,hQCover,hULNext,hTLNext,hRLNext,hOutput⟩

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.same_rows_swapped_r_step
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.same_rows_swapped_r_first_exit
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.same_rows_swapped_r_five_following

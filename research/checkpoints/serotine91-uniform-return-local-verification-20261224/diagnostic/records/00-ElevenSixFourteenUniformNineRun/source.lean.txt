import P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport

/-!
Conditional SAME-row nine runs and their first four exit.
All rows and carries are the supplied functions. No global realization is
asserted by the separate closed local arithmetic witness below.
Source-only until original strict compilation, replay, and audit.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NineRunState (a e u : Nat → Nat) (A E L i k : Nat) : Prop :=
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

def OutgoingNineProfile (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))

def alternatingPhase (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => 9 - alternatingPhase k n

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

private theorem physical_right_one_nine
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hRL : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hui : u i ≤ 5 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u i = 4 ∨ u i = 9) ∧
    carry u (L-(i+1)) = 0 ∧ T i = 9 ∧ carry T (L-(i+1)) = 1 ∧
    R i = 9 ∧ carry R (L-(i+1)) = 1 ∧ Q i = 9 ∧
    carry T (i+1) = 0 ∧ carry R (i+1) = 0 ∧
    ((u i = 4 ∧ carry u (i+1) = 0) ∨
     (u i = 9 ∧ carry u (i+1) = 1)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hRight : carry R (L-i) = 1 := hRB
  have hRLow : carry R i = 0 := hRL
  have hRNG : carry R L = 0 := hR0
  have hTNG : carry T L = 0 := hT0
  have htransport :=
    ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport
      u L i hu hi hU0 hT0 hUL hUB hTL hTB hui
  obtain ⟨hEtaBound,_hThetaBound,_hPhiBound,hCases,hNine,hFourZero,hFourOne,hFive⟩ :=
    htransport
  have hCasesFinal : u i = 4 ∨ u i = 9 := by
    rcases hCases with h4 | h5 | h9
    · exact Or.inl h4
    · have hz : carry R (L-i) = 0 := (hFive h5).2.2.2.1
      omega
    · exact Or.inr h9
  have hmain :
      carry u (L-(i+1)) = 0 ∧ T i = 9 ∧ carry T (L-(i+1)) = 1 ∧
      R i = 9 ∧ carry R (L-(i+1)) = 1 ∧ carry T (i+1) = 0 ∧
      ((u i = 4 ∧ carry u (i+1) = 0) ∨
       (u i = 9 ∧ carry u (i+1) = 1)) := by
    rcases hCasesFinal with h4 | h9
    · have hEtaZero : carry u (L-(i+1)) = 0 := by
        by_cases hz : carry u (L-(i+1)) = 0
        · exact hz
        · have heOne : carry u (L-(i+1)) = 1 := by omega
          have hrZero : carry R (L-i) = 0 := (hFourOne h4 heOne).2.2.1
          omega
      obtain ⟨hT9,hR9,hThetaOne,hBackEq,hULNext,hTLNext⟩ := hFourZero h4 hEtaZero
      change carry R (L-i) = carry R (L-(i+1)) at hBackEq
      have hPhiOne : carry R (L-(i+1)) = 1 := by omega
      exact ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,Or.inl ⟨h4,hULNext⟩⟩
    · obtain ⟨hEtaZero,hT9,hThetaOne,hR9,hBackEq,hULNext,hTLNext⟩ := hNine h9
      change carry R (L-i) = carry R (L-(i+1)) at hBackEq
      have hPhiOne : carry R (L-(i+1)) = 1 := by omega
      exact ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,Or.inr ⟨h9,hULNext⟩⟩
  obtain ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,hUCases⟩ := hmain
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hemit := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  have hind : L-1-i = L-(i+1) := by omega
  rw [hind] at hemit
  change Q i = (R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hemit
  rw [hR9,hRLow,hPhiOne] at hemit
  have hQ9 : Q i = 9 := hemit
  have hRLNext : carry R (i+1) = 0 := by
    change (R i+carry R i)/10 = 0
    rw [hR9,hRLow]
  exact ⟨hCasesFinal,hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hQ9,hTLNext,hRLNext,hUCases⟩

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

theorem same_rows_nine_run_step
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
    (hstate : NineRunState a e u A E L i k) :
    OutgoingNineProfile u L (i+1) ∧
    (u (i+1) = 9 → NineRunState a e u A E L (i+1) (9-k)) := by
  unfold NineRunState at hstate
  obtain ⟨hk,haPrevious,haLow,hePrevious,heLow,heBackPrevious,heBack,
    hUL,hUB,hTL,hTB,hRL,hRB⟩ := hstate
  have hiE : i+1 < E := by omega
  have hiL : i+1 < L := by omega
  have hprev : (i+1)-1 = i := by omega
  have haOut := output_bounded a (i+1)
  have haBack := carry_bounded a A ha.2.2.1 (A-(i+1))
    (Nat.sub_le A (i+1))
  have heBalance := growth_identity a A (i+1) ha hag (by omega) hroom
  rw [hprev,hae (i+1) hiE,haPrevious] at heBalance
  have hkUpper : k ≤ 5 := by
    rcases hk with h4 | h5 <;> omega
  have heUpper : e (i+1) ≤ 15 := by omega
  have heReflection := back_equation e E (i+1) he hiE
  rw [heBack] at heReflection
  have heBackNext := carry_bounded e E he.2.2.1 (E-((i+1)+1))
    (Nat.sub_le E ((i+1)+1))
  have heLower : 9 ≤ e (i+1) := by omega
  have huBalance := growth_identity e E (i+1) he heg (by omega) hiE
  rw [hprev,heu (i+1) hiL,heBackPrevious,hePrevious,heBack] at huBalance
  have huOutput : u (i+1) = output e (i+1) := by omega
  have heColumn := column_equation e (i+1)
  change output e (i+1)+10*carry e ((i+1)+1) =
    e (i+1)+carry e (i+1) at heColumn
  rw [heLow,Nat.add_zero] at heColumn
  have heOut := output_bounded e (i+1)
  have huCases : u (i+1) ≤ 5 ∨ u (i+1) = 9 := by
    by_cases hz : carry e ((i+1)+1) = 0
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hprofile : OutgoingNineProfile u L (i+1) :=
    physical_right_one_nine u L (i+1) hu hiL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB huCases
  refine ⟨hprofile,?_⟩
  intro hU9
  have heNine : e (i+1) = 9 := by omega
  have heLowNext : carry e ((i+1)+1) = 0 := by omega
  have heBackNextOne : carry e (E-((i+1)+1)) = 1 := by omega
  have haColumn := column_equation a (i+1)
  change output a (i+1)+10*carry a ((i+1)+1) =
    a (i+1)+carry a (i+1) at haColumn
  rw [haLow] at haColumn
  have haReflection := back_equation a A (i+1) ha hroom
  have haBackNext := carry_bounded a A ha.2.2.1 (A-((i+1)+1))
    (Nat.sub_le A ((i+1)+1))
  have hPhaseBalance :
      a (i+1)+carry a (A-(i+1)) =
        (9-k)+10*carry a ((i+1)+1) := by omega
  have hphase := middle_phase_of_nine (a (i+1)) k
    (carry a ((i+1)+1)) (carry a (A-(i+1))) (carry a (A-((i+1)+1)))
    hk haBack haBackNext haReflection hPhaseBalance
  have hkNext : 9-k = 4 ∨ 9-k = 5 := by
    rcases hk with h4 | h5
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨_hCases,hUBNext,_hT9,hTBNext,_hR9,hRBNext,_hQ9,
    hTLNext,hRLNext,hULCases⟩ := hprofile
  have hULNext : carry u ((i+1)+1) = 1 := by
    rcases hULCases with hFour | hNine
    · omega
    · exact hNine.2
  unfold NineRunState
  exact ⟨hkNext,hphase.2,hphase.1,heNine,heLowNext,heBack,heBackNextOne,
    hULNext,hUBNext,hTLNext,hTBNext,hRLNext,hRBNext⟩

theorem same_rows_nine_run_or_first_four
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
    (∃ j, j < n ∧
      NineRunState a e u A E L (i+j) (alternatingPhase k j) ∧
      u (i+j+1) = 4 ∧
      (∀ r, r < j → u (i+r+1) = 9) ∧
      (∀ r, r ≤ j → OutgoingNineProfile u L (i+r+1))) ∨
    (NineRunState a e u A E L (i+n) (alternatingPhase k n) ∧
      (∀ r, r < n → u (i+r+1) = 9) ∧
      (∀ r, r < n → OutgoingNineProfile u L (i+r+1))) := by
  induction n with
  | zero =>
      intro _hroom
      refine Or.inr ⟨?_,?_,?_⟩
      · simpa only [Nat.add_zero,alternatingPhase] using hstate
      · intro r hr
        omega
      · intro r hr
        omega
  | succ n ih =>
      intro hroom
      have hroomPrevious : i+n < A := by omega
      rcases ih hroomPrevious with hExit | hRun
      · obtain ⟨j,hjn,hStateJ,hFour,hBefore,hProfiles⟩ := hExit
        exact Or.inl ⟨j,by omega,hStateJ,hFour,hBefore,hProfiles⟩
      · obtain ⟨hStateN,hBefore,hProfiles⟩ := hRun
        have hStep := same_rows_nine_run_step a e u A E L (i+n)
          (alternatingPhase k n) ha he hu hAE hEL hag heg hae heu
          hU0 hT0 hR0 (by omega) hStateN
        have hProfilesNext :
            ∀ r, r ≤ n → OutgoingNineProfile u L (i+r+1) := by
          intro r hr
          by_cases hrn : r < n
          · exact hProfiles r hrn
          · have heq : r = n := by omega
            subst r
            exact hStep.1
        have hCover : u (i+n+1) = 4 ∨ u (i+n+1) = 9 := hStep.1.1
        rcases hCover with hFour | hNine
        · exact Or.inl ⟨n,by omega,hStateN,hFour,hBefore,hProfilesNext⟩
        · refine Or.inr ⟨?_,?_,?_⟩
          · simpa only [Nat.add_assoc,alternatingPhase] using hStep.2 hNine
          · intro r hr
            by_cases hrn : r < n
            · exact hBefore r hrn
            · have heq : r = n := by omega
              subst r
              exact hNine
          · intro r hr
            exact hProfilesNext r (by omega)

/-! A finite scalar diagram only: no row function, Admissible premise,
canonical decimal, orbit, or global realization is claimed. -/
def LocalFourExitDiagram (u13 u14 q13 q14 : Nat) : Prop :=
  -- coefficient bounds F at 12/13/14
  (0 ≤ 18 ∧ 9 ≤ 18 ∧ 3 ≤ 18) ∧
  -- coefficient bounds A at 12/13/14
  (4 ≤ 18 ∧ 9 ≤ 18 ∧ 12 ≤ 18) ∧
  -- coefficient bounds E at 12/13/14
  (9 ≤ 18 ∧ 14 ≤ 18 ∧ 2 ≤ 18) ∧
  -- coefficient bounds U at 12/13/14
  (14 ≤ 18 ∧ u13 ≤ 18 ∧ u14 ≤ 18) ∧
  -- coefficient bounds T at 12/13/14
  (9 ≤ 18 ∧ 9 ≤ 18 ∧ 15 ≤ 18) ∧
  -- coefficient bounds R at 12/13/14
  (9 ≤ 18 ∧ 9 ≤ 18 ∧ 10 ≤ 18) ∧
  -- coefficient bounds Q at 12/13/14
  (9 ≤ 18 ∧ q13 ≤ 18 ∧ q14 ≤ 18) ∧
  -- coefficient bounds S at 12/13/14
  (9 ≤ 18 ∧ 9 ≤ 18 ∧ 10 ≤ 18) ∧
  -- coefficient bounds Z at 12/13/14
  (9 ≤ 18 ∧ 9 ≤ 18 ∧ 0 ≤ 18) ∧
  -- coefficient bounds W at 12/13/14
  (9 ≤ 18 ∧ 9 ≤ 18 ∧ 1 ≤ 18) ∧
  -- local low bits F at 13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local low bits A at 13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
  -- local low bits E at 13/14/15
  (0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local low bits U at 13/14/15
  (1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local low bits T at 13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
  -- local low bits R at 13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
  -- local low bits Q at 13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local low bits S at 13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
  -- local low bits Z at 13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits F at 12/13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits A at 12/13/14/15
  (0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits E at 12/13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits U at 12/13/14/15
  (1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat)) ∧
  -- local reflected bits T at 12/13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits R at 12/13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits Q at 12/13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits S at 12/13/14/15
  (1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local reflected bits Z at 12/13/14/15
  (0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat) ∧ 0 ≤ (1 : Nat)) ∧
  -- local low equation F 13
  (0 = (9+0)/10) ∧
  -- local reflected equation F 13
  (0 = (9+0)/10) ∧
  -- local low equation A 13
  (0 = (9+0)/10) ∧
  -- local reflected equation A 13
  (1 = (9+1)/10) ∧
  -- local low equation E 13
  (1 = (14+0)/10) ∧
  -- local reflected equation E 13
  (1 = (14+0)/10) ∧
  -- local low equation U 13
  (0 = (u13+1)/10) ∧
  -- local reflected equation U 13
  (0 = (u13+0)/10) ∧
  -- local low equation T 13
  (0 = (9+0)/10) ∧
  -- local reflected equation T 13
  (1 = (9+1)/10) ∧
  -- local low equation R 13
  (0 = (9+0)/10) ∧
  -- local reflected equation R 13
  (1 = (9+1)/10) ∧
  -- local low equation Q 13
  (1 = (q13+1)/10) ∧
  -- local reflected equation Q 13
  (0 = (q13+0)/10) ∧
  -- local low equation S 13
  (0 = (9+0)/10) ∧
  -- local reflected equation S 13
  (1 = (9+1)/10) ∧
  -- local low equation Z 13
  (1 = (9+1)/10) ∧
  -- local reflected equation Z 13
  (0 = (9+0)/10) ∧
  -- local growth F to A at 13
  (9+10*0 = (9+0)%10+0+0) ∧
  -- local growth A to E at 13
  (14+10*0 = (9+0)%10+4+1) ∧
  -- local growth E to U at 13
  (u13+10*1 = (14+0)%10+9+1) ∧
  -- local growth Q to S at 13
  (9+10*0 = (q13+1)%10+9+0) ∧
  -- local nongrowth U to T at 13
  (9 = (u13+1)%10+(u13+0)%10) ∧
  -- local nongrowth T to R at 13
  (9 = (9+0)%10+(9+1)%10) ∧
  -- local nongrowth R to Q at 13
  (q13 = (9+0)%10+(9+1)%10) ∧
  -- local nongrowth S to Z at 13
  (9 = (9+0)%10+(9+1)%10) ∧
  -- local nongrowth Z to W at 13
  (9 = (9+1)%10+(9+0)%10) ∧
  -- local low equation F 14
  (0 = (3+0)/10) ∧
  -- local reflected equation F 14
  (0 = (3+0)/10) ∧
  -- local low equation A 14
  (1 = (12+0)/10) ∧
  -- local reflected equation A 14
  (1 = (12+0)/10) ∧
  -- local low equation E 14
  (0 = (2+1)/10) ∧
  -- local reflected equation E 14
  (0 = (2+0)/10) ∧
  -- local low equation U 14
  (0 = (u14+0)/10) ∧
  -- local reflected equation U 14
  (0 = (u14+1)/10) ∧
  -- local low equation T 14
  (1 = (15+0)/10) ∧
  -- local reflected equation T 14
  (1 = (15+0)/10) ∧
  -- local low equation R 14
  (1 = (10+0)/10) ∧
  -- local reflected equation R 14
  (1 = (10+0)/10) ∧
  -- local low equation Q 14
  (0 = (q14+1)/10) ∧
  -- local reflected equation Q 14
  (0 = (q14+0)/10) ∧
  -- local low equation S 14
  (1 = (10+0)/10) ∧
  -- local reflected equation S 14
  (1 = (10+0)/10) ∧
  -- local low equation Z 14
  (0 = (0+1)/10) ∧
  -- local reflected equation Z 14
  (0 = (0+0)/10) ∧
  -- local growth F to A at 14
  (12+10*0 = (3+0)%10+9+0) ∧
  -- local growth A to E at 14
  (2+10*1 = (12+0)%10+9+1) ∧
  -- local growth E to U at 14
  (u14+10*1 = (2+1)%10+14+0) ∧
  -- local growth Q to S at 14
  (10+10*0 = (q14+1)%10+q13+0) ∧
  -- local nongrowth U to T at 14
  (15 = (u14+0)%10+(u14+1)%10) ∧
  -- local nongrowth T to R at 14
  (10 = (15+0)%10+(15+0)%10) ∧
  -- local nongrowth R to Q at 14
  (q14 = (10+0)%10+(10+0)%10) ∧
  -- local nongrowth S to Z at 14
  (0 = (10+0)%10+(10+0)%10) ∧
  -- local nongrowth Z to W at 14
  (1 = (0+1)%10+(0+0)%10) ∧
  -- displayed W coefficients remain small
  (9 ≤ (9 : Nat) ∧ 9 ≤ (9 : Nat) ∧ 1 ≤ (9 : Nat)) ∧
  -- displayed Q14 belongs to the local generic cover
  (q14 = 0 ∨ q14 = 1 ∨ q14 = 2 ∨ q14 = 4 ∨ q14 = 9)

theorem local_four_exit_diagram :
    ∃ u13 u14 q13 q14 : Nat,
      u13 = 4 ∧ u14 = 7 ∧ q13 = 9 ∧ q14 = 0 ∧
      LocalFourExitDiagram u13 u14 q13 q14 := by
  refine ⟨4,7,9,0,rfl,rfl,rfl,rfl,?_⟩
  unfold LocalFourExitDiagram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_step
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.same_rows_nine_run_or_first_four
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun.local_four_exit_diagram

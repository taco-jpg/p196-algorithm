import P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
A silent oldest4 mirror departure has a unique next oldest value9.
Its transitional q column is14; the ordinary nine state returns at i+2.
The actual gamma and delta carries are both1, derived from the growing
emission and reflected recurrence. No forward-palindrome premise is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorFourSilentNextProfile
    (v q p : Nat → Nat) (V W i : Nat) : Prop :=
  i+2 < V ∧
  v (i+1) = 9 ∧ q (i+1) = 14 ∧ p (i+1) = 9 ∧
  carry v (i+1) = 0 ∧ carry v (V-(i+1)) = 1 ∧
  carry q (i+1) = 1 ∧ carry q (W-(i+1)) = 1 ∧
  carry p (i+1) = 0 ∧ carry p (W-(i+1)) = 1 ∧
  carry v (i+2) = 0 ∧ carry v (V-(i+2)) = 1 ∧
  carry q (i+2) = 1 ∧ carry q (W-(i+2)) = 0 ∧
  carry p (i+2) = 0 ∧ carry p (W-(i+2)) = 1 ∧
  NineCorridorState v q p V W (i+2)

theorem mirror_four_silent_nine_successor
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hProfile : MirrorFirstDepartureProfile v q p d V W i)
    (hFour : v i = 4) (hNextNine : d (i+1) = 9) :
    MirrorFirstDepartureProfile v q p d V W i ∧
      MirrorFourSilentNextProfile v q p V W i := by
  have hCuts := hProfile
  dsimp only [MirrorFirstDepartureProfile] at hCuts
  rcases hCuts with ⟨hRoom, _, _, hAlphaBound, hBetaBound, hGammaBound,
    hVL, hQL, _, _, _, hCases⟩
  have hFourCuts :
      carry q (W-(i+1)) = 1 ∧ carry p (W-(i+1)) = 1 ∧
      carry p (i+1) = 0 := by
    rcases hCases with hFourCase | hFive | hSix | hSeven | hEight
    · obtain ⟨_, hAlpha, hBeta, _, hPL, _⟩ := hFourCase
      exact ⟨hAlpha, hBeta, hPL⟩
    · have h := hFive.1
      omega
    · have h := hSix.1
      omega
    · have h := hSeven.1
      omega
    · have h := hEight.1
      omega
  obtain ⟨hQHighOne, hPHighOne, hPLowZero⟩ := hFourCuts
  have hiV : i < V := by omega
  have hjW : i+1 < W := by omega
  have hNextIndex : (i+1)+1 = i+2 := by omega
  have hVPreviousReflect : V-1-i = V-(i+1) := by omega
  have hVReflect : V-1-(i+1) = V-(i+2) := by omega
  have hWReflect : W-1-(i+1) = W-(i+2) := by omega
  have hVBound := hv.2.2.1 (i+1) hRoom
  have hQBound := hq.2.2.1 (i+1) hjW
  have hPBound := hp.2.2.1 (i+1) hjW
  have hDeltaBound := carry_bounded v V hv.2.2.1
    (V-(i+2)) (Nat.sub_le V (i+2))
  have hEtaBound := carry_bounded q W hq.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hThetaBound := carry_bounded p W hp.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hVLNextBound := carry_bounded v V hv.2.2.1 (i+2) (by omega)
  have hQLNextBound := carry_bounded q W hq.2.2.1 (i+2) (by omega)
  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+2) (by omega)
  have hDelay :
      extended v V (V-(i+1)) = 4 + carry v (V-(i+1)) := by
    have h := folded_delay_update v V i hiV hv.2.2.2.1
    rw [hFour, hVPreviousReflect] at h
    omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVL, hDelay] at hEmission
  simp only [Nat.add_zero] at hEmission
  have hVLow := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).1
  rw [hNextIndex, hVL] at hVLow
  simp only [Nat.add_zero] at hVLow
  have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2
  rw [hVReflect] at hVHigh
  have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
  rw [hNextIndex, hQL] at hQLow
  have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
  rw [hWReflect, hQHighOne] at hQHigh
  have hQLNextOne : carry q (i+2) = 1 := by omega
  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
  rw [hqp (i+1) hjW, hNextIndex, hQLNextOne, hQHighOne, hQL, hWReflect] at hQP
  have hPLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1
  rw [hNextIndex, hPLowZero] at hPLow
  simp only [Nat.add_zero] at hPLow
  have hPHigh := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2
  rw [hWReflect, hPHighOne] at hPHigh
  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG
  rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPHighOne, hPLowZero, hWReflect] at hPD
  have hPHNextOne : carry p (W-(i+2)) = 1 := by omega
  have hPCases : p (i+1) = 9 ∨ p (i+1) = 14 := by omega
  have hQCases : q (i+1) = 14 ∨ q (i+1) = 16 := by omega
  have hQFourteen : q (i+1) = 14 := by omega
  have hPNine : p (i+1) = 9 := by omega
  have hQHNextZero : carry q (W-(i+2)) = 0 := by omega
  have hGammaOne : carry v (V-(i+1)) = 1 := by omega
  have hVNextNine : v (i+1) = 9 := by omega
  have hDeltaOne : carry v (V-(i+2)) = 1 := by
    rw [hGammaOne, hVNextNine] at hVHigh
    omega
  have hVLNextZero : carry v (i+2) = 0 := by
    rw [hVNextNine] at hVLow
    omega
  have hPLNextZero : carry p (i+2) = 0 := by
    rw [hPNine] at hPLow
    omega
  have hNewRoom : i+2 < V := by
    by_cases hEnd : i+2 = V
    · rw [hEnd] at hVLNextZero
      omega
    · omega
  have hOrdinary : NineCorridorState v q p V W (i+2) := by
    refine ⟨?_, hVLNextZero, hDeltaOne, hQLNextOne, hQHNextZero,
      hPLNextZero, hPHNextOne⟩
    have hPreviousIndex : i+2-1 = i+1 := by omega
    rw [hPreviousIndex]
    exact hVNextNine
  exact ⟨hProfile, hNewRoom, hVNextNine, hQFourteen, hPNine,
    hVL, hGammaOne, hQL, hQHighOne, hPLowZero, hPHighOne,
    hVLNextZero, hDeltaOne, hQLNextOne, hQHNextZero,
    hPLNextZero, hPHNextOne, hOrdinary⟩

#print axioms mirror_four_silent_nine_successor

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor

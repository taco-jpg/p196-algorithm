import P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The physical seven arm of the supplied forward mirror profile cannot
silently pass a second target nine. No occurrence or global exclusion
is inferred. All four ancestral rows and the same forward profile remain.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem mirror_seven_forces_next_target_non_nine
    (v q p d r : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)
    (hSeven : v i = 7) :
    MirrorForwardDepartureProfile v q p d r V W i ∧ d (i+1) ≠ 9 := by
  refine ⟨hProfile, ?_⟩
  intro hNextNine
  have hForwardCuts := hProfile
  dsimp only [MirrorForwardDepartureProfile] at hForwardCuts
  rcases hForwardCuts with ⟨hMirror, _, _, _, _, hForwardCases⟩
  have hSelected :
      carry q (W-(i+1)) = 0 ∧ carry p (W-(i+1)) = 1 ∧
      p i = 14 ∧ d i = 9 := by
    rcases hForwardCases with hFour | hSevenCase | hEight
    · have hFourValue := hFour.1
      omega
    · rcases hSevenCase with ⟨_, hAlpha, hBeta, _, hP, hD, _⟩
      exact ⟨hAlpha, hBeta, hP, hD⟩
    · have hEightValue := hEight.1
      omega
  obtain ⟨hQHighZero, hPHighOne, hPFourteen, hDNine⟩ := hSelected
  dsimp only [MirrorFirstDepartureProfile] at hMirror
  rcases hMirror with ⟨hRoom, _, _, _, _, hGammaBound,
    hVLowZero, hQLowOne, _, _, hDValue, _⟩
  have hPLowOne : carry p (i+1) = 1 := by
    rw [hPFourteen, hDNine, hPHighOne] at hDValue
    omega
  have hiV : i < V := by omega
  have hjW : i+1 < W := by omega
  have hNextIndex : (i+1)+1 = i+2 := by omega
  have hPreviousReflect : V-1-i = V-(i+1) := by omega
  have hNextReflect : W-1-(i+1) = W-(i+2) := by omega
  have hEtaBound := carry_bounded q W hq.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hThetaBound := carry_bounded p W hp.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hQLNextBound := carry_bounded q W hq.2.2.1 (i+2) (by omega)
  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+2) (by omega)
  have hPBound := hp.2.2.1 (i+1) hjW
  have hDelay :
      extended v V (V-(i+1)) = 7+carry v (V-(i+1)) := by
    have h := folded_delay_update v V i hiV hv.2.2.2.1
    rw [hSeven, hPreviousReflect] at h
    omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVLowZero, hDelay] at hEmission
  have hQLower : 7 ≤ q (i+1) := by omega
  have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
  rw [hQHighZero, hNextReflect] at hQHigh
  have hQUpper : q (i+1) ≤ 9 := by omega
  have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
  rw [hNextIndex, hQLowOne] at hQLow
  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
  rw [hqp (i+1) hjW, hNextIndex, hQLowOne, hQHighZero, hNextReflect] at hQP
  have hPLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1
  rw [hNextIndex, hPLowOne] at hPLow
  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG
  rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPLowOne, hPHighOne,
    hNextReflect] at hPD
  have hPNextFourteen : p (i+1) = 14 := by omega
  omega

#print axioms mirror_seven_forces_next_target_non_nine

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine

import P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine

/-!
SOURCE_ONLY_NATIVE_PENDING.
A correlated next-cell refinement of the same supplied forward mirror
profile. The existing next-non-nine theorem is reused. The oldest input
is inspected only at i+1; the endpoint equality i+2=V is not excluded.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorSevenNextCorrelatedProfile
    (v q p d r : Nat → Nat) (V W i : Nat) : Prop :=
  let γ := carry v (V-(i+1))
  let η := carry q (W-(i+2))
  let θ := carry p (W-(i+2))
  let ε := carry d (W-(i+2))
  γ ≤ 1 ∧ η ≤ 1 ∧ θ ≤ 1 ∧ ε ≤ 1 ∧
  carry q (i+2) = 0 ∧ carry p (i+2) = 1 ∧ carry d (i+2) = 1 ∧
  ((v (i+1) = 0 ∧ q (i+1) = 7 ∧ p (i+1) = 16 ∧
      d (i+1) = 14 ∧ r (i+1) = 9 ∧
      γ = 0 ∧ η = 1 ∧ θ = 1 ∧ ε = 1) ∨
   (q (i+1) = 8 ∧ p (i+1) = 17+η ∧
      d (i+1) = 15+2*η+θ ∧ r (i+1) = 10+4*η+2*θ+ε ∧
      ((v (i+1) = 1 ∧ γ = 0) ∨ (v (i+1) = 10 ∧ γ = 1))))

theorem mirror_seven_next_correlated_profile
    (v q p d r : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hd : Admissible W d) (hr : Admissible W r)
    (hvG : carry v V = 1) (hqNG : carry q W = 0)
    (hpNG : carry p W = 0) (hdNG : carry d W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hdr : ∀ j, j < W → nextColumns d W j = r j)
    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)
    (hSeven : v i = 7) :
    MirrorForwardDepartureProfile v q p d r V W i ∧
    d (i+1) ≠ 9 ∧ MirrorSevenNextCorrelatedProfile v q p d r V W i := by
  obtain ⟨hOriginal, hNotNine⟩ :=
    mirror_seven_forces_next_target_non_nine v q p d r V W i
      hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hProfile hSeven
  refine ⟨hOriginal, hNotNine, ?_⟩
  have hForwardCuts := hProfile
  dsimp only [MirrorForwardDepartureProfile] at hForwardCuts
  rcases hForwardCuts with ⟨hMirror, _, _, _, _, hForwardCases⟩
  have hSelected :
      carry q (W-(i+1)) = 0 ∧ carry p (W-(i+1)) = 1 ∧
      p i = 14 ∧ d i = 9 ∧ carry d (i+1) = 0 ∧
      carry d (W-(i+1)) = 1 ∧ carry r (W-(i+1)) = 1 := by
    rcases hForwardCases with hFour | hSevenCase | hEight
    · have hFourValue := hFour.1
      omega
    · rcases hSevenCase with
        ⟨_, hAlpha, hBeta, _, hP, hD, _, hDLow, hDelta, hRHigh⟩
      exact ⟨hAlpha, hBeta, hP, hD, hDLow, hDelta, hRHigh⟩
    · have hEightValue := hEight.1
      omega
  obtain ⟨hQHighZero, hPHighOne, hPFourteen, hDNine,
    hDLowZero, hDHighOne, hRHighOne⟩ := hSelected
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
  have hVNextReflect : V-1-(i+1) = V-(i+2) := by omega
  have hNextReflect : W-1-(i+1) = W-(i+2) := by omega
  have hEtaBound := carry_bounded q W hq.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hThetaBound := carry_bounded p W hp.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hEpsilonBound := carry_bounded d W hd.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hRNextBound := carry_bounded r W hr.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hVNextBound := carry_bounded v V hv.2.2.1
    (V-(i+2)) (Nat.sub_le V (i+2))
  have hQLNextBound := carry_bounded q W hq.2.2.1 (i+2) (by omega)
  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+2) (by omega)
  have hDLNextBound := carry_bounded d W hd.2.2.1 (i+2) (by omega)
  have hVBound := hv.2.2.1 (i+1) hRoom
  have hPBound := hp.2.2.1 (i+1) hjW
  have hDBound := hd.2.2.1 (i+1) hjW
  have hDelay :
      extended v V (V-(i+1)) = 7+carry v (V-(i+1)) := by
    have h := folded_delay_update v V i hiV hv.2.2.2.1
    rw [hSeven, hPreviousReflect] at h
    omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVLowZero, hDelay] at hEmission
  change q (i+1) = v (i+1) % 10 + (7+carry v (V-(i+1))) at hEmission
  have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2
  rw [hVNextReflect] at hVHigh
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
  rw [hpd (i+1) hjW, hNextIndex, hPLowOne, hPHighOne, hNextReflect] at hPD
  have hDHigh := (folded_carry_transition d W (i+1) hjW hd.2.2.2.1).2
  rw [hDHighOne, hNextReflect] at hDHigh
  have hDLowerNine : 9 ≤ d (i+1) := by omega
  have hDLowerTen : 10 ≤ d (i+1) := by omega
  have hDLow := (folded_carry_transition d W (i+1) hjW hd.2.2.2.1).1
  rw [hNextIndex, hDLowZero] at hDLow
  simp only [Nat.add_zero] at hDLow
  have hDLowNextOne : carry d (i+2) = 1 := by omega
  have hRHigh := (folded_carry_transition r W (i+1) hjW hr.2.2.2.1).2
  rw [hRHighOne, hNextReflect] at hRHigh
  have hRLower : 9 ≤ r (i+1) := by omega
  have hDR := next_column_no_overflow d W (i+1) hjW hd.2.2.2.1 hdNG
  rw [hdr (i+1) hjW, hNextIndex, hDLowZero, hDHighOne, hNextReflect,
    hDLowNextOne] at hDR
  change r (i+1)+20 = 2*d (i+1)+carry d (W-(i+2)) at hDR
  have hDLowerFourteen : 14 ≤ d (i+1) := by omega
  have hQNotNine : q (i+1) ≠ 9 := by
    intro hQNine
    have hQLocal := hQLow
    have hQPLocal := hQP
    rw [hQNine] at hQLocal hQPLocal
    have hQLastOne : carry q (i+2) = 1 := by omega
    rw [hQLastOne] at hQPLocal
    have hPLower : 9 ≤ p (i+1) := by omega
    have hPUpper : p (i+1) ≤ 10 := by omega
    have hPLastOne : carry p (i+2) = 1 := by omega
    have hPDLocal := hPD
    rw [hPLastOne] at hPDLocal
    omega
  have hQUpperEight : q (i+1) ≤ 8 := by omega
  have hQLowNextZero : carry q (i+2) = 0 := by omega
  rw [hQLowNextZero] at hQP
  change p (i+1) = 2*q (i+1)+1+carry q (W-(i+2)) at hQP
  have hPLowerFifteen : 15 ≤ p (i+1) := by omega
  have hPLowNextOne : carry p (i+2) = 1 := by omega
  rw [hPLowNextOne] at hPD
  change d (i+1)+20 = 2*p (i+1)+1+carry p (W-(i+2)) at hPD
  dsimp only [MirrorSevenNextCorrelatedProfile]
  refine ⟨hGammaBound, hEtaBound, hThetaBound, hEpsilonBound,
    hQLowNextZero, hPLowNextOne, hDLowNextOne, ?_⟩
  by_cases hQSeven : q (i+1) = 7
  · have hQPLocal := hQP
    rw [hQSeven] at hQPLocal
    have hEtaOne : carry q (W-(i+2)) = 1 := by omega
    have hThetaOne : carry p (W-(i+2)) = 1 := by omega
    have hPSixteen : p (i+1) = 16 := by omega
    have hDFourteen : d (i+1) = 14 := by omega
    have hEpsilonOne : carry d (W-(i+2)) = 1 := by omega
    have hRNine : r (i+1) = 9 := by omega
    have hEmissionLocal := hEmission
    rw [hQSeven] at hEmissionLocal
    have hGammaZero : carry v (V-(i+1)) = 0 := by omega
    have hVHighLocal := hVHigh
    rw [hGammaZero] at hEmissionLocal hVHighLocal
    have hVZero : v (i+1) = 0 := by omega
    left
    exact ⟨hVZero, hQSeven, hPSixteen, hDFourteen, hRNine,
      hGammaZero, hEtaOne, hThetaOne, hEpsilonOne⟩
  · have hQEight : q (i+1) = 8 := by omega
    have hQPLocal := hQP
    rw [hQEight] at hQPLocal
    have hPValue : p (i+1) = 17+carry q (W-(i+2)) := by omega
    have hDNextValue :
        d (i+1) = 15+2*carry q (W-(i+2))+carry p (W-(i+2)) := by omega
    have hRNextValue :
        r (i+1) = 10+4*carry q (W-(i+2))+2*carry p (W-(i+2))+
          carry d (W-(i+2)) := by omega
    have hEmissionLocal := hEmission
    rw [hQEight] at hEmissionLocal
    have hOldestCases :
        (v (i+1) = 1 ∧ carry v (V-(i+1)) = 0) ∨
        (v (i+1) = 10 ∧ carry v (V-(i+1)) = 1) := by
      by_cases hGammaZero : carry v (V-(i+1)) = 0
      · have hVHighLocal := hVHigh
        rw [hGammaZero] at hEmissionLocal hVHighLocal
        left
        refine ⟨?_, hGammaZero⟩
        omega
      · have hGammaOne : carry v (V-(i+1)) = 1 := by omega
        have hVHighLocal := hVHigh
        rw [hGammaOne] at hEmissionLocal hVHighLocal
        right
        refine ⟨?_, hGammaOne⟩
        omega
    right
    exact ⟨hQEight, hPValue, hDNextValue, hRNextValue, hOldestCases⟩

#print axioms mirror_seven_next_correlated_profile

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile

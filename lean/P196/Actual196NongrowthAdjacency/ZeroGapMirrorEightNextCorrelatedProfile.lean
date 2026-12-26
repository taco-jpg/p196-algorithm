import P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The remaining mirror8 next-cell refinement keeps every reflected bit
physical. The beta=0 arm forces the next target at least14. If that
target is9, beta=1 and the next q/p columns are16/14, with the correlated
r alternatives9/0. No extra i+2<V premise is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorEightNextCorrelatedProfile
    (v q p d r : Nat → Nat) (V W i : Nat) : Prop :=
  let β := carry p (W-(i+1))
  let δ := carry d (W-(i+1))
  let γ := carry v (V-(i+1))
  let η := carry q (W-(i+2))
  let θ := carry p (W-(i+2))
  let ε := carry d (W-(i+2))
  γ ≤ 1 ∧ η ≤ 1 ∧ θ ≤ 1 ∧ ε ≤ 1 ∧ carry q (i+2) = 1 ∧
  (β = 0 →
    δ = 1 ∧ carry r (W-(i+1)) = 1 ∧
    carry p (i+2) = 0 ∧ carry d (i+2) = 1 ∧ 14 ≤ d (i+1) ∧
    ((q (i+1) = 12 ∧ η = 1 ∧ θ = 1 ∧ p (i+1) = 6 ∧
        d (i+1) = 14 ∧ r (i+1) = 9+ε) ∨
     (q (i+1) = 13 ∧ p (i+1) = 7+η ∧
        d (i+1) = 15+2*η+θ ∧ r (i+1) = 11+4*η+2*θ+ε))) ∧
  (d (i+1) = 9 →
    β = 1 ∧ η = 1 ∧ θ = 0 ∧ ε = δ ∧
    i+2 < V ∧ q (i+1) = 16 ∧ p (i+1) = 14 ∧
    carry p (i+2) = 1 ∧ carry d (i+2) = 1 ∧ r i = 10+δ ∧
    ((δ = 0 ∧ r (i+1) = 9) ∨ (δ = 1 ∧ r (i+1) = 0)) ∧
    ((γ = 0 ∧ v (i+1) = 8 ∧ i+2 < V) ∨
     (γ = 1 ∧ v (i+1) = 17)))

theorem mirror_eight_next_correlated_profile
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
    (hEight : v i = 8) :
    MirrorForwardDepartureProfile v q p d r V W i ∧
    MirrorEightNextCorrelatedProfile v q p d r V W i := by
  refine ⟨hProfile, ?_⟩
  have hForward := hProfile
  dsimp only [MirrorForwardDepartureProfile] at hForward
  rcases hForward with ⟨hMirror, _, _, hRHighAt, hDeltaBound, hCases⟩
  have hSelected :
      carry q (W-(i+1)) = 1 ∧ p i = 17 ∧
      d i = 14+carry p (W-(i+1)) ∧
      r i = 8+2*carry p (W-(i+1))+carry d (W-(i+1)) ∧
      carry d (i+1) = 1 ∧ 9 ≤ r i := by
    rcases hCases with hFour | hSeven | hEightCase
    · have hFourValue := hFour.1
      omega
    · have hSevenValue := hSeven.1
      omega
    · rcases hEightCase with ⟨_, hAlpha, _, hP, hD, hR, hDLow, hRLower, _⟩
      exact ⟨hAlpha, hP, hD, hR, hDLow, hRLower⟩
  obtain ⟨hQHighOne, hPSeventeen, hDValueAt, hRValueAt, hDLowOne, hRLowerAt⟩ :=
    hSelected
  dsimp only [MirrorFirstDepartureProfile] at hMirror
  rcases hMirror with ⟨hRoom, _, _, _, hBetaBound, hGammaBound,
    hVLowZero, hQLowOne, _, _, hDValue, _⟩
  have hPLowOne : carry p (i+1) = 1 := by
    rw [hPSeventeen, hDValueAt] at hDValue
    omega
  have hiV : i < V := by omega
  have hiW : i < W := by omega
  have hjW : i+1 < W := by omega
  have hNextIndex : (i+1)+1 = i+2 := by omega
  have hPreviousReflect : V-1-i = V-(i+1) := by omega
  have hVNextReflect : V-1-(i+1) = V-(i+2) := by omega
  have hRAtReflect : W-1-i = W-(i+1) := by omega
  have hNextReflect : W-1-(i+1) = W-(i+2) := by omega
  have hEtaBound := carry_bounded q W hq.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hThetaBound := carry_bounded p W hp.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hEpsilonBound := carry_bounded d W hd.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hRNextBound := carry_bounded r W hr.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hRCurrentBound := carry_bounded r W hr.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hVNextBound := carry_bounded v V hv.2.2.1
    (V-(i+2)) (Nat.sub_le V (i+2))
  have hVBound := hv.2.2.1 (i+1) hRoom
  have hPBound := hp.2.2.1 (i+1) hjW
  have hDBound := hd.2.2.1 (i+1) hjW
  have hDelay :
      extended v V (V-(i+1)) = 8+carry v (V-(i+1)) := by
    have h := folded_delay_update v V i hiV hv.2.2.2.1
    rw [hEight, hPreviousReflect] at h
    omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVLowZero, hDelay] at hEmission
  change q (i+1) = v (i+1) % 10 + (8+carry v (V-(i+1))) at hEmission
  have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2
  rw [hVNextReflect] at hVHigh
  have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
  rw [hQHighOne, hNextReflect] at hQHigh
  have hQLower : 9 ≤ q (i+1) := by omega
  have hQFirstZero : carry q 1 = 0 := by
    have hOuter := (folded_carry_transition q W 0 hq.1 hq.2.2.2.1).2
    simp only [Nat.sub_zero, hqNG] at hOuter
    have hSmall : q 0 ≤ 9 := by omega
    change q 0 / 10 = 0
    omega
  have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
  rw [hNextIndex, hQLowOne] at hQLow
  have hQBound := hq.2.2.1 (i+1) hjW
  have hQLowNextOne : carry q (i+2) = 1 := by omega
  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
  rw [hqp (i+1) hjW, hNextIndex, hQLowOne, hQHighOne,
    hNextReflect, hQLowNextOne] at hQP
  have hPValueNext :
      p (i+1)+19 = 2*q (i+1)+carry q (W-(i+2)) := by omega
  have hPHigh := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2
  rw [hNextReflect] at hPHigh
  have hPLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1
  rw [hNextIndex, hPLowOne] at hPLow
  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG
  rw [hpd (i+1) hjW, hNextIndex, hPLowOne, hNextReflect] at hPD
  have hDHigh := (folded_carry_transition d W (i+1) hjW hd.2.2.2.1).2
  rw [hNextReflect] at hDHigh
  have hDLow := (folded_carry_transition d W (i+1) hjW hd.2.2.2.1).1
  rw [hNextIndex, hDLowOne] at hDLow
  have hDR := next_column_no_overflow d W (i+1) hjW hd.2.2.2.1 hdNG
  rw [hdr (i+1) hjW, hNextIndex, hDLowOne, hNextReflect] at hDR
  have hRHighOriginal := (folded_carry_transition r W i hiW hr.2.2.2.1).2
  rw [hRHighAt, hRAtReflect] at hRHighOriginal
  have hRHighNext := (folded_carry_transition r W (i+1) hjW hr.2.2.2.1).2
  rw [hNextReflect] at hRHighNext
  have hZeroBranch :
      carry p (W-(i+1)) = 0 →
      carry d (W-(i+1)) = 1 ∧ carry r (W-(i+1)) = 1 ∧
      carry p (i+2) = 0 ∧ carry d (i+2) = 1 ∧ 14 ≤ d (i+1) ∧
      ((q (i+1) = 12 ∧ carry q (W-(i+2)) = 1 ∧
          carry p (W-(i+2)) = 1 ∧ p (i+1) = 6 ∧
          d (i+1) = 14 ∧ r (i+1) = 9+carry d (W-(i+2))) ∨
       (q (i+1) = 13 ∧ p (i+1) = 7+carry q (W-(i+2)) ∧
          d (i+1) = 15+2*carry q (W-(i+2))+carry p (W-(i+2)) ∧
          r (i+1) = 11+4*carry q (W-(i+2))+2*carry p (W-(i+2))+
            carry d (W-(i+2)))) := by
    intro hBetaZero
    have hDeltaOne : carry d (W-(i+1)) = 1 := by omega
    have hRNine : r i = 9 := by omega
    have hRHighOne : carry r (W-(i+1)) = 1 := by omega
    have hRLower : 9 ≤ r (i+1) := by omega
    have hPUpper : p (i+1) ≤ 9 := by omega
    have hDLowerNine : 9 ≤ d (i+1) := by omega
    have hDNotNine : d (i+1) ≠ 9 := by
      intro hNine
      have hDL : carry d (i+2) = 1 := by omega
      omega
    have hDLowerTen : 10 ≤ d (i+1) := by omega
    have hDLowNextOne : carry d (i+2) = 1 := by omega
    have hDLowerFourteen : 14 ≤ d (i+1) := by omega
    have hPLowNextZero : carry p (i+2) = 0 := by omega
    have hPRange : 6 ≤ p (i+1) ∧ p (i+1) ≤ 8 := by omega
    have hQCases : q (i+1) = 12 ∨ q (i+1) = 13 := by omega
    refine ⟨hDeltaOne, hRHighOne, hPLowNextZero, hDLowNextOne,
      hDLowerFourteen, ?_⟩
    rcases hQCases with hTwelve | hThirteen
    · left
      have hEtaOne : carry q (W-(i+2)) = 1 := by omega
      have hThetaOne : carry p (W-(i+2)) = 1 := by omega
      have hPSix : p (i+1) = 6 := by omega
      have hDFourteen : d (i+1) = 14 := by omega
      have hRValue : r (i+1) = 9+carry d (W-(i+2)) := by omega
      exact ⟨hTwelve, hEtaOne, hThetaOne, hPSix, hDFourteen, hRValue⟩
    · right
      have hPValue : p (i+1) = 7+carry q (W-(i+2)) := by omega
      have hDNextValue :
          d (i+1) = 15+2*carry q (W-(i+2))+carry p (W-(i+2)) := by omega
      have hRNextValue :
          r (i+1) = 11+4*carry q (W-(i+2))+2*carry p (W-(i+2))+
            carry d (W-(i+2)) := by omega
      exact ⟨hThirteen, hPValue, hDNextValue, hRNextValue⟩
  dsimp only [MirrorEightNextCorrelatedProfile]
  refine ⟨hGammaBound, hEtaBound, hThetaBound, hEpsilonBound,
    hQLowNextOne, hZeroBranch, ?_⟩
  intro hDNine
  have hBetaOne : carry p (W-(i+1)) = 1 := by
    by_cases hZero : carry p (W-(i+1)) = 0
    · have hFourteen := (hZeroBranch hZero).2.2.2.2.1
      omega
    · omega
  have hPLower : 9 ≤ p (i+1) := by omega
  have hPLowNextOne : carry p (i+2) = 1 := by omega
  have hDLowNextOne : carry d (i+2) = 1 := by omega
  have hPFourteen : p (i+1) = 14 := by omega
  have hThetaZero : carry p (W-(i+2)) = 0 := by omega
  have hQSixteen : q (i+1) = 16 := by omega
  have hEtaOne : carry q (W-(i+2)) = 1 := by omega
  have hStrictNextRoom : i+2 < V := by
    by_cases hEq : i+2 = V
    · have hFirstIndex : W-(i+2) = 1 := by omega
      have hImpossible := hEtaOne
      rw [hFirstIndex, hQFirstZero] at hImpossible
      omega
    · omega
  have hEpsilonDelta : carry d (W-(i+2)) = carry d (W-(i+1)) := by omega
  have hRAt : r i = 10+carry d (W-(i+1)) := by omega
  have hRCases :
      (carry d (W-(i+1)) = 0 ∧ r (i+1) = 9) ∨
      (carry d (W-(i+1)) = 1 ∧ r (i+1) = 0) := by
    by_cases hZero : carry d (W-(i+1)) = 0
    · left
      exact ⟨hZero, by omega⟩
    · right
      exact ⟨by omega, by omega⟩
  have hOldestCases :
      (carry v (V-(i+1)) = 0 ∧ v (i+1) = 8 ∧ i+2 < V) ∨
      (carry v (V-(i+1)) = 1 ∧ v (i+1) = 17) := by
    by_cases hGammaZero : carry v (V-(i+1)) = 0
    · have hVEight : v (i+1) = 8 := by omega
      left
      exact ⟨hGammaZero, hVEight, hStrictNextRoom⟩
    · have hGammaOne : carry v (V-(i+1)) = 1 := by omega
      have hVSeventeen : v (i+1) = 17 := by omega
      right
      exact ⟨hGammaOne, hVSeventeen⟩
  exact ⟨hBetaOne, hEtaOne, hThetaZero, hEpsilonDelta, hStrictNextRoom, hQSixteen,
    hPFourteen, hPLowNextOne, hDLowNextOne, hRAt, hRCases, hOldestCases⟩

#print axioms mirror_eight_next_correlated_profile

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile

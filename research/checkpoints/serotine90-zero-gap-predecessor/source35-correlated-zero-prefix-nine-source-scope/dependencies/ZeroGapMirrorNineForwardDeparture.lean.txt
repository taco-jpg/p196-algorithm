import P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The supplied SAME forward row is used only through its admissibility,
full d-to-r join, and physical reflected cut at3. The target nine prefix,
including both silent14 transition columns, transports those cuts to
the SAME first mirror departure. Values5/6 are excluded; the4/7/8
alternatives retain the actual reflected alpha, beta and delta carries.
The private forward_nine_ports helper below is copied byte-for-byte from
the reviewed Source35 forward supplier00b8; no private imported call is made.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorForwardDepartureProfile
    (v q p d r : Nat → Nat) (V W j : Nat) : Prop :=
  let α := carry q (W-(j+1))
  let β := carry p (W-(j+1))
  let δ := carry d (W-(j+1))
  MirrorFirstDepartureProfile v q p d V W j ∧
  carry d j = 0 ∧ carry d (W-j) = 1 ∧ carry r (W-j) = 1 ∧
  δ ≤ 1 ∧
  ((v j = 4 ∧ α = 1 ∧ β = 1 ∧ q j = 14 ∧ p j = 9 ∧
      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧
      carry r (W-(j+1)) = 1) ∨
   (v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14 ∧
      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧
      carry r (W-(j+1)) = 1) ∨
   (v j = 8 ∧ α = 1 ∧ q j = 18 ∧ p j = 17 ∧
      d j = 14+β ∧ r j = 8+2*β+δ ∧ carry d (j+1) = 1 ∧
      9 ≤ r j ∧ r j ≤ 11))

private theorem forward_nine_ports
    (d r : Nat → Nat) (W i : Nat)
    (hd : Admissible W d) (hr : Admissible W r)
    (hdNG : carry d W = 0)
    (hdr : ∀ j, j < W → nextColumns d W j = r j)
    (hi3 : 3 ≤ i) (hiW : i < W)
    (hdLow3 : carry d 3 = 0)
    (hdHigh3 : carry d (W-3) = 1)
    (hrHigh3 : carry r (W-3) = 1)
    (hNines : ∀ j, 3 ≤ j → j < i → d j = 9) :
    carry d i = 0 ∧ carry d (W-i) = 1 ∧ carry r (W-i) = 1 := by
  have hRun : ∀ n, 3+n ≤ i →
      carry d (3+n) = 0 ∧ carry d (W-(3+n)) = 1 ∧
      carry r (W-(3+n)) = 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using And.intro hdLow3 (And.intro hdHigh3 hrHigh3)
    | succ n ih =>
      intro hn
      obtain ⟨hLow, hHigh, hRHigh⟩ := ih (by omega)
      have hj : 3+n < W := by omega
      have hNine : d (3+n) = 9 := hNines (3+n) (by omega) (by omega)
      have hReflect : W-1-(3+n) = W-((3+n)+1) := by omega
      have hDBound := carry_bounded d W hd.2.2.1
        (W-((3+n)+1)) (Nat.sub_le W ((3+n)+1))
      have hDLow := (folded_carry_transition d W (3+n) hj hd.2.2.2.1).1
      rw [hNine, hLow] at hDLow
      have hLowNext : carry d ((3+n)+1) = 0 := by omega
      have hDHigh := (folded_carry_transition d W (3+n) hj hd.2.2.2.1).2
      rw [hHigh, hNine, hReflect] at hDHigh
      have hHighNext : carry d (W-((3+n)+1)) = 1 := by omega
      have hEmit := next_column_no_overflow d W (3+n) hj hd.2.2.2.1 hdNG
      rw [hdr (3+n) hj, hLowNext, hHigh, hNine, hLow, hReflect,
        hHighNext] at hEmit
      have hRNine : r (3+n) = 9 := by omega
      have hRBound := carry_bounded r W hr.2.2.1
        (W-((3+n)+1)) (Nat.sub_le W ((3+n)+1))
      have hRCell := (folded_carry_transition r W (3+n) hj hr.2.2.2.1).2
      rw [hRHigh, hRNine, hReflect] at hRCell
      have hRHighNext : carry r (W-((3+n)+1)) = 1 := by omega
      have hIndex : 3+Nat.succ n = (3+n)+1 := by omega
      simpa only [hIndex] using And.intro hLowNext (And.intro hHighNext hRHighNext)
  have hIndex : 3+(i-3) = i := by omega
  have h := hRun (i-3) (by omega)
  simpa only [hIndex] using h

private theorem mirror_departure_forward_profile
    (v q p d r : Nat → Nat) (V W j : Nat)
    (hd : Admissible W d) (hr : Admissible W r)
    (hdNG : carry d W = 0)
    (hdr : ∀ s, s < W → nextColumns d W s = r s)
    (hWidth : V+1 = W)
    (hProfile : MirrorFirstDepartureProfile v q p d V W j)
    (hdLow : carry d j = 0) (hdHigh : carry d (W-j) = 1)
    (hrHigh : carry r (W-j) = 1) :
    MirrorForwardDepartureProfile v q p d r V W j := by
  have hOriginal := hProfile
  have hCuts := hProfile
  dsimp only [MirrorFirstDepartureProfile] at hCuts
  rcases hCuts with ⟨hRoom, hLower, hUpper, hAlpha, hBeta, hGamma,
    hVLow, hQLow, hQValue, hPValue, hDValue, hCases⟩
  have hjW : j < W := by omega
  have hReflect : W-1-j = W-(j+1) := by omega
  have hDeltaBound := carry_bounded d W hd.2.2.1
    (W-(j+1)) (Nat.sub_le W (j+1))
  have hRNextBound := carry_bounded r W hr.2.2.1
    (W-(j+1)) (Nat.sub_le W (j+1))
  have hDHighCell := (folded_carry_transition d W j hjW hd.2.2.2.1).2
  rw [hdHigh, hReflect] at hDHighCell
  have hDLower : 9 ≤ d j := by omega
  have hRHighCell := (folded_carry_transition r W j hjW hr.2.2.2.1).2
  rw [hrHigh, hReflect] at hRHighCell
  have hRLower : 9 ≤ r j := by omega
  have hDLowCell := (folded_carry_transition d W j hjW hd.2.2.2.1).1
  rw [hdLow] at hDLowCell
  have hForward := next_column_no_overflow d W j hjW hd.2.2.2.1 hdNG
  rw [hdr j hjW, hdLow, hdHigh, hReflect] at hForward
  dsimp only [MirrorForwardDepartureProfile]
  refine ⟨hOriginal, hdLow, hdHigh, hrHigh, hDeltaBound, ?_⟩
  rcases hCases with hFour | hFive | hSix | hSeven | hEight
  · rcases hFour with ⟨hVFour, hAlphaOne, hBetaOne, hPNine, hPLowZero, hDNine⟩
    have hQFourteen : q j = 14 := by omega
    rw [hDNine] at hDLowCell hDHighCell hForward
    have hDLowNextZero : carry d (j+1) = 0 := by omega
    have hDeltaOne : carry d (W-(j+1)) = 1 := by omega
    rw [hDLowNextZero, hDeltaOne] at hForward
    have hRNine : r j = 9 := by omega
    rw [hRNine] at hRHighCell
    have hRHighNextOne : carry r (W-(j+1)) = 1 := by omega
    left
    exact ⟨hVFour, hAlphaOne, hBetaOne, hQFourteen, hPNine,
      hDNine, hRNine, hDLowNextZero, hDeltaOne, hRHighNextOne⟩
  · rcases hFive with ⟨hVFive, hPFive, hPLowOne, hDFive⟩
    omega
  · rcases hSix with ⟨hVSix, hPSix, hPLowOne, hDSix⟩
    omega
  · rcases hSeven with ⟨hVSeven, hPSeven, hPLowOne, hDSeven⟩
    have hAlphaZero : carry q (W-(j+1)) = 0 := by
      by_cases hZero : carry q (W-(j+1)) = 0
      · exact hZero
      · have hOne : carry q (W-(j+1)) = 1 := by omega
        have hDTen : 10 ≤ d j := by omega
        have hDEleven : d j ≤ 11 := by omega
        have hDLowNextOne : carry d (j+1) = 1 := by omega
        rw [hDLowNextOne] at hForward
        omega
    have hBetaOne : carry p (W-(j+1)) = 1 := by omega
    have hDNine : d j = 9 := by omega
    have hQSeventeen : q j = 17 := by omega
    have hPFourteen : p j = 14 := by omega
    rw [hDNine] at hDLowCell hDHighCell hForward
    have hDLowNextZero : carry d (j+1) = 0 := by omega
    have hDeltaOne : carry d (W-(j+1)) = 1 := by omega
    rw [hDLowNextZero, hDeltaOne] at hForward
    have hRNine : r j = 9 := by omega
    rw [hRNine] at hRHighCell
    have hRHighNextOne : carry r (W-(j+1)) = 1 := by omega
    right; left
    exact ⟨hVSeven, hAlphaZero, hBetaOne, hQSeventeen, hPFourteen,
      hDNine, hRNine, hDLowNextZero, hDeltaOne, hRHighNextOne⟩
  · rcases hEight with ⟨hVEight, hPEight, hPLowOne, hDEight⟩
    have hAlphaOne : carry q (W-(j+1)) = 1 := by
      by_cases hOne : carry q (W-(j+1)) = 1
      · exact hOne
      · have hZero : carry q (W-(j+1)) = 0 := by omega
        have hDTwelve : 12 ≤ d j := by omega
        have hDThirteen : d j ≤ 13 := by omega
        have hDLowNextOne : carry d (j+1) = 1 := by omega
        rw [hDLowNextOne] at hForward
        omega
    have hQEighteen : q j = 18 := by omega
    have hPSeventeen : p j = 17 := by omega
    have hDFourteen : d j = 14+carry p (W-(j+1)) := by omega
    have hDLowNextOne : carry d (j+1) = 1 := by omega
    rw [hDLowNextOne] at hForward
    have hRValue :
        r j = 8+2*carry p (W-(j+1))+carry d (W-(j+1)) := by omega
    have hRUpper : r j ≤ 11 := by omega
    right; right
    exact ⟨hVEight, hAlphaOne, hQEighteen, hPSeventeen,
      hDFourteen, hRValue, hDLowNextOne, hRLower, hRUpper⟩

theorem mirror_first_departure_forward_restriction
    (v q p d r : Nat → Nat) (V W i j : Nat)
    (hd : Admissible W d) (hr : Admissible W r)
    (hdNG : carry d W = 0)
    (hdr : ∀ s, s < W → nextColumns d W s = r s)
    (hWidth : V+1 = W) (hi3 : 3 ≤ i)
    (hBefore : ∀ s, 3 ≤ s → s < i → d s = 9)
    (hAt : d i = 9) (hNext : d (i+1) = 9)
    (hjStart : i+2 ≤ j)
    (hMirrorPrefix : ∀ s, i+2 ≤ s → s < j →
      MirrorNineColumn v q p d V W s)
    (hProfile : MirrorFirstDepartureProfile v q p d V W j)
    (hdLow3 : carry d 3 = 0)
    (hdHigh3 : carry d (W-3) = 1)
    (hrHigh3 : carry r (W-3) = 1) :
    MirrorForwardDepartureProfile v q p d r V W j := by
  have hCuts := hProfile
  dsimp only [MirrorFirstDepartureProfile] at hCuts
  have hRoom : j+1 < V := hCuts.1
  have hjW : j < W := by omega
  have hTargetNines : ∀ s, 3 ≤ s → s < j → d s = 9 := by
    intro s hs3 hsj
    by_cases hsBefore : s < i
    · exact hBefore s hs3 hsBefore
    · by_cases hsAt : s = i
      · simpa only [hsAt] using hAt
      · by_cases hsNext : s = i+1
        · simpa only [hsNext] using hNext
        · have hsMirror : i+2 ≤ s := by omega
          exact (hMirrorPrefix s hsMirror hsj).2.2.2.1
  have hPorts := forward_nine_ports d r W j hd hr hdNG hdr
    (by omega) hjW hdLow3 hdHigh3 hrHigh3 hTargetNines
  exact mirror_departure_forward_profile v q p d r V W j hd hr hdNG hdr
    hWidth hProfile hPorts.1 hPorts.2.1 hPorts.2.2

#print axioms mirror_first_departure_forward_restriction

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

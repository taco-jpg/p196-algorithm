import P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow

/-! SOURCE_ONLY_NATIVE_PENDING.
A SAME forward source35 row supplies two reflected carry ports.
The actual nine corridor transports those ports to the first v departure.
This is a conditional restriction, not a global source35 selector.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ForwardFifteenDepartureProfile
    (v q p d r : Nat → Nat) (W i : Nat) : Prop :=
  let α := carry q (W-(i+1))
  let β := carry p (W-(i+1))
  let δ := carry d (W-(i+1))
  carry d i = 0 ∧ carry d (W-i) = 1 ∧ carry r (W-i) = 1 ∧
  (v i = 14 ∨ v i = 18) ∧
  (v i = 14 → q i = 4 ∧ p i = 9 ∧ α = 0 ∧ β = 1 ∧
    d i = 9 ∧ r i = 9) ∧
  (v i = 18 → q i = 8 ∧ p i = 17+α ∧ d i = 14+2*α+β ∧
    r i = 8+4*α+2*β+δ ∧ 9 ≤ r i ∧ r i ≤ 15)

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

theorem source35_first_departure_fourteen_or_eighteen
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
    (hRoom : i+1 < V)
    (hState : NineCorridorState v q p V W i)
    (hProfile : FirstDepartureProfile v q p d V W i)
    (hi5 : 5 ≤ i)
    (hdLow3 : carry d 3 = 0)
    (hdHigh3 : carry d (W-3) = 1)
    (hrHigh3 : carry r (W-3) = 1)
    (hNines : ∀ j, 3 ≤ j → j < i → d j = 9) :
    ForwardFifteenDepartureProfile v q p d r W i := by
  have hStateOriginal := hState
  have hProfileOriginal := hProfile
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  rcases hProfile with ⟨hvLower, hvUpper, hAlphaBound, hBetaBound,
    hGammaBound, hVLowNext, hQLowNext, hQValue, hPValue, hDValue, hCases⟩
  clear hCases
  have hiW : i < W := by omega
  have hjW : i+1 < W := by omega
  obtain ⟨hDLowI, hDHighI, hRHighI⟩ :=
    forward_nine_ports d r W i hd hr hdNG hdr (by omega) hiW
      hdLow3 hdHigh3 hrHigh3 hNines
  have hReflect : W-1-i = W-(i+1) := by omega
  have hDeltaBound := carry_bounded d W hd.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hRNextBound := carry_bounded r W hr.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hDHigh := (folded_carry_transition d W i hiW hd.2.2.2.1).2
  rw [hDHighI, hReflect] at hDHigh
  have hDLower : 9 ≤ d i := by omega
  have hRHigh := (folded_carry_transition r W i hiW hr.2.2.2.1).2
  rw [hRHighI, hReflect] at hRHigh
  have hRLower : 9 ≤ r i := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPL] at hPLow
  have hDLow := (folded_carry_transition d W i hiW hd.2.2.2.1).1
  rw [hDLowI] at hDLow
  have hDR := next_column_no_overflow d W i hiW hd.2.2.2.1 hdNG
  rw [hdr i hiW, hDHighI, hDLowI, hReflect] at hDR
  have hNotFifteen : v i ≠ 15 := by
    intro hFifteen
    have hPRange : 11 ≤ p i ∧ p i ≤ 12 := by omega
    have hPLowNext : carry p (i+1) = 1 := by omega
    omega
  have hNotSixteen : v i ≠ 16 := by
    intro hSixteen
    have hPRange : 13 ≤ p i ∧ p i ≤ 14 := by omega
    have hPLowNext : carry p (i+1) = 1 := by omega
    have hNine : d i = 9 := by omega
    have hHighNext : carry d (W-(i+1)) = 1 := by omega
    have hFollowing :=
      sixteen_departure_target_nine_next_low v q p d V W i
        hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hRoom
        hStateOriginal hProfileOriginal hSixteen hNine
    have hNextBound := carry_bounded d W hd.2.2.1
      (W-((i+1)+1)) (Nat.sub_le W ((i+1)+1))
    have hNextReflect : W-1-(i+1) = W-((i+1)+1) := by omega
    have hNextHigh := (folded_carry_transition d W (i+1) hjW hd.2.2.2.1).2
    rw [hHighNext, hNextReflect] at hNextHigh
    have hNextLow : d (i+1) ≤ 8 := hFollowing.2.2
    omega
  have hNotSeventeen : v i ≠ 17 := by
    intro hSeventeen
    have hPRange : 15 ≤ p i ∧ p i ≤ 16 := by omega
    have hPLowNext : carry p (i+1) = 1 := by omega
    have hDRange : 10 ≤ d i ∧ d i ≤ 13 := by omega
    have hDLowNext : carry d (i+1) = 1 := by omega
    omega
  have hReduced : v i = 14 ∨ v i = 18 := by omega
  refine ⟨hDLowI, hDHighI, hRHighI, hReduced, ?_, ?_⟩
  · intro hFourteen
    have hAlphaZero : carry q (W-(i+1)) = 0 := by
      apply Classical.byContradiction
      intro hNonzero
      have hAlphaOne : carry q (W-(i+1)) = 1 := by omega
      have hPTen : p i = 10 := by omega
      have hPLowNext : carry p (i+1) = 1 := by omega
      omega
    have hPNine : p i = 9 := by omega
    have hPLowNext : carry p (i+1) = 0 := by omega
    have hBetaOne : carry p (W-(i+1)) = 1 := by omega
    have hDNine : d i = 9 := by omega
    have hDeltaOne : carry d (W-(i+1)) = 1 := by omega
    have hDLowNext : carry d (i+1) = 0 := by omega
    have hRNine : r i = 9 := by omega
    exact ⟨by omega, hPNine, hAlphaZero, hBetaOne, hDNine, hRNine⟩
  · intro hEighteen
    have hPRange : 17 ≤ p i ∧ p i ≤ 18 := by omega
    have hPLowNext : carry p (i+1) = 1 := by omega
    have hDRange : 14 ≤ d i ∧ d i ≤ 17 := by omega
    have hDLowNext : carry d (i+1) = 1 := by omega
    exact ⟨by omega, by omega, by omega, by omega, hRLower, by omega⟩

#print axioms source35_first_departure_fourteen_or_eighteen

end P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction

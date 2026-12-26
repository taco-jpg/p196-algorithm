import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

/-! SOURCE_ONLY_NATIVE_PENDING.
The SAME first v-departure16 can preserve target9 for only its own column.
The following target column is at most8; all carries remain physical.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem sixteen_departure_target_nine_next_low
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hRoom : i+1 < V)
    (hState : NineCorridorState v q p V W i)
    (hProfile : FirstDepartureProfile v q p d V W i)
    (hSixteen : v i = 16) (hNine : d i = 9) :
    q (i+1) ≤ 16 ∧ p (i+1) ≤ 13 ∧ d (i+1) ≤ 8 := by
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  rcases hProfile with ⟨hvLower, hvUpper, hAlphaBound, hBetaBound,
    hGammaBound, hVLowNext, hQLowNext, hQValue, hPValue, hDValue, hCases⟩
  clear hCases
  have hiV : i < V := by omega
  have hiW : i < W := by omega
  have hjW : i+1 < W := by omega
  have hPRange : 13 ≤ p i ∧ p i ≤ 14 := by omega
  have hPLowCell := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPL] at hPLowCell
  have hPLowNext : carry p (i+1) = 1 := by omega
  have hAlpha : carry q (W-(i+1)) = 1 := by omega
  have hBeta : carry p (W-(i+1)) = 1 := by omega
  have hVReflect : V-1-i = V-(i+1) := by omega
  have hDelay := folded_delay_update v V i hiV hv.2.2.2.1
  rw [hVReflect, hSixteen] at hDelay
  have hDelayBound : extended v V (V-(i+1)) ≤ 7 := by omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVLowNext] at hEmission
  have hMod := Nat.mod_lt (v (i+1)+1) (by decide : 0 < 10)
  have hQNext : q (i+1) ≤ 16 := by omega
  have hReflect : W-1-(i+1) = W-((i+1)+1) := by omega
  have hQNextBound := carry_bounded q W hq.2.2.1
    (W-((i+1)+1)) (Nat.sub_le W ((i+1)+1))
  have hQNextLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
  rw [hQLowNext] at hQNextLow
  have hQNextHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
  rw [hAlpha, hReflect] at hQNextHigh
  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
  rw [hqp (i+1) hjW, hQLowNext, hAlpha, hReflect] at hQP
  have hPNext : p (i+1) ≤ 13 := by omega
  have hPNextBound := carry_bounded p W hp.2.2.1
    (W-((i+1)+1)) (Nat.sub_le W ((i+1)+1))
  have hPNextHigh := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2
  rw [hBeta, hReflect] at hPNextHigh
  have hPNextLower : 9 ≤ p (i+1) := by omega
  have hPNextLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1
  rw [hPLowNext] at hPNextLow
  have hPNextLowOne : carry p ((i+1)+1) = 1 := by omega
  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG
  rw [hpd (i+1) hjW, hPLowNext, hPNextLowOne, hBeta, hReflect] at hPD
  have hDNext : d (i+1) ≤ 8 := by omega
  exact ⟨hQNext, hPNext, hDNext⟩

#print axioms sixteen_departure_target_nine_next_low

end P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow

import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

/-! SOURCE_ONLY_NATIVE_PENDING.
The SAME first18 departure cannot have both next reflected q/p ports zero.
Its next physical column is retained; no independent carry assignment is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem eighteen_departure_reflected_ports_nonzero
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
    (hEighteen : v i = 18) :
    1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧
    15 ≤ d i ∧ d i ≤ 17 := by
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  rcases hProfile with ⟨hvLower, hvUpper, hAlphaBound, hBetaBound,
    hGammaBound, hVLowNext, hQLowNext, hQValue, hPValue, hDValue, hCases⟩
  clear hCases
  have hiV : i < V := by omega
  have hiW : i < W := by omega
  have hjW : i+1 < W := by omega
  have hVReflect : V-1-i = V-(i+1) := by omega
  have hDelay := folded_delay_update v V i hiV hv.2.2.2.1
  rw [hVReflect, hEighteen] at hDelay
  have hDelayLower : 8 ≤ extended v V (V-(i+1)) := by omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW] at hEmission
  have hQNextLower : 8 ≤ q (i+1) := by omega
  have hNonzero : 1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) := by
    apply Classical.byContradiction
    intro hZeroSum
    have hAlphaZero : carry q (W-(i+1)) = 0 := by omega
    have hBetaZero : carry p (W-(i+1)) = 0 := by omega
    have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
    rw [hAlphaZero] at hQHigh
    have hQNextUpper : q (i+1) ≤ 9 := by omega
    have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
    rw [hQLowNext] at hQLow
    have hQNextLowZero : carry q ((i+1)+1) = 0 := by omega
    have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
    rw [hqp (i+1) hjW, hQNextLowZero, hAlphaZero, hQLowNext] at hQP
    have hPNextLower : 16 ≤ p (i+1) := by omega
    have hPHigh := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2
    rw [hBetaZero] at hPHigh
    omega
  have hPRange : 17 ≤ p i ∧ p i ≤ 18 := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPL] at hPLow
  have hPLowNext : carry p (i+1) = 1 := by omega
  exact ⟨hNonzero, by omega, by omega⟩

#print axioms eighteen_departure_reflected_ports_nonzero

end P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts

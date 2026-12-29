import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-! Work in progress, SOURCE_ONLY_UNCOMPILED. Uniform incoming interval
and exact small-target allocations, followed by the coupled reset arms.
The frozen E4/E0 packet is not changed by this additive source. -/
namespace Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

structure IncomingFollowingCell (A B : Nat → Nat) (V i : Nat) : Prop where
  coefficient_bound : A (i + 1) ≤ 18
  reflected_bit : backCarry A V (i + 1) ≤ 1
  next_reflected_bit : backCarry A V (i + 1 + 1) ≤ 1
  low_quotient : carry A (i + 1 + 1) = A (i + 1) / 10
  reflected_quotient : backCarry A V (i + 1) =
    (A (i + 1) + backCarry A V (i + 1 + 1)) / 10
  balance : B (i + 1) + 10 * carry A (i + 1 + 1) =
    A (i + 1) + A i + backCarry A V (i + 1)

private theorem quotient_bounds (n c : Nat) (h : c = n / 10) :
    10 * c ≤ n ∧ n ≤ 10 * c + 9 := by
  have hm := Nat.mod_lt n (by decide : 0 < 10)
  have he := Nat.mod_add_div n 10
  rw [← h] at he
  omega

/-- Every physical next incoming cell, with its actual low/reflected
quotients and adjacent-coefficient balance retained. -/
theorem following_incoming_cell (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V) :
    IncomingFollowingCell A B V i := by
  have ha := hC.incoming_admissible
  have hw := hC.width
  have hb := (folded_carry_transition A V (i + 1) hroom ha.2.2.2.1).2
  have ib : V - (i + 1 + 1) = V - 1 - (i + 1) := by omega
  have hback : backCarry A V (i + 1) =
      (A (i + 1) + backCarry A V (i + 1 + 1)) / 10 := by
    simpa only [backCarry, ib] using hb
  have hlow : carry A (i + 1 + 1) = A (i + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = A (i + 1) / 10
    rw [hD.incoming_next_low, Nat.add_zero]
  have he := next_column_overflow_interior A V (i + 1) (by omega)
    hroom ha.2.2.2.1 hC.incoming_growing
  rw [hC.incoming_columns (i + 1) (by omega)] at he
  have ip : V - (i + 1) + 1 = V - i := by omega
  rw [ip] at he
  have he' : B (i + 1) +
      10 * (carry A (i + 1 + 1) + backCarry A V i) =
        A (i + 1) + A i + carry A (i + 1) + backCarry A V (i + 1) := by
    simpa only [backCarry, Nat.add_sub_cancel] using he
  rw [hD.incoming_cut.back, hD.incoming_next_low] at he'
  refine ⟨ha.2.2.1 (i + 1) hroom,
    backCarry_bounded A V (i + 1) ha.2.2.1,
    backCarry_bounded A V (i + 1 + 1) ha.2.2.1, hlow, hback, ?_⟩
  simpa only [Nat.add_zero] using he'

/-- The incoming edge bounds the next B coefficient by an interval of
length ten about the actual A departure coefficient. -/
theorem following_incoming_interval (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V) :
    A i ≤ B (i + 1) ∧ B (i + 1) ≤ A i + 10 := by
  have h := following_incoming_cell A B G E V U i hC hD hroom
  have a := h.coefficient_bound
  have b := h.reflected_bit
  have c := h.next_reflected_bit
  have q := quotient_bounds (A (i + 1)) (carry A (i + 1 + 1)) h.low_quotient
  have r := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) h.reflected_quotient
  have e := h.balance
  by_cases hl0 : carry A (i + 1 + 1) = 0
  · constructor <;> omega
  · have hl1 : carry A (i + 1 + 1) = 1 := by omega
    have hb1 : backCarry A V (i + 1) = 1 := by omega
    constructor <;> omega

/-- All small target offsets retain the two correlated incoming
allocations. The impossible offset-zero high branch is not used alone. -/
theorem following_small_allocation (A B G E : Nat → Nat) (V U i d : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V)
    (hd : d ≤ 8) (hvalue : B (i + 1) = A i + d) :
    (A (i + 1) = d ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = d + 9 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1) := by
  have h := following_incoming_cell A B G E V U i hC hD hroom
  have a := h.coefficient_bound
  have b := h.reflected_bit
  have c := h.next_reflected_bit
  have q := quotient_bounds (A (i + 1)) (carry A (i + 1 + 1)) h.low_quotient
  have r := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) h.reflected_quotient
  have e := h.balance
  rw [hvalue] at e
  by_cases hl0 : carry A (i + 1 + 1) = 0
  · have hb0 : backCarry A V (i + 1) = 0 := by omega
    exact Or.inl ⟨by omega, hl0, hb0⟩
  · have hl1 : carry A (i + 1 + 1) = 1 := by omega
    have hb1 : backCarry A V (i + 1) = 1 := by omega
    exact Or.inr ⟨by omega, hl1, hb1⟩

/-- The upper endpoint is a genuine source-nine wrap with both actual
reflected carries one. No independent bit is selected. -/
theorem following_maximal_allocation (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V)
    (hvalue : B (i + 1) = A i + 10) :
    A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
      backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1 := by
  have h := following_incoming_cell A B G E V U i hC hD hroom
  have a := h.coefficient_bound
  have b := h.reflected_bit
  have c := h.next_reflected_bit
  have q := quotient_bounds (A (i + 1)) (carry A (i + 1 + 1)) h.low_quotient
  have r := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) h.reflected_quotient
  have e := h.balance
  rw [hvalue] at e
  have hl0 : carry A (i + 1 + 1) = 0 := by omega
  exact ⟨by omega, hl0, by omega, by omega⟩

/-- Literal private port transport from the selected Quartet donor. -/
private theorem physical_step_ports (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U) : StepPorts B G E U i := by
  have idx : U-(i+1)=U-1-i := by omega
  have prev : U-(i-1)=U-i+1 := by omega
  have br := (folded_carry_transition B U i hi hC.source_admissible.2.2.2.1).2
  have gr := (folded_carry_transition G U i hi hC.middle_admissible.2.2.2.1).2
  have bc := next_column_no_overflow B U i hi hC.source_admissible.2.2.2.1
    hC.source_nongrowing
  rw [hC.source_columns i hi] at bc
  have gc := next_column_overflow_interior G U i hi0 hi hC.middle_admissible.2.2.2.1
    hC.middle_growing
  rw [hC.middle_columns i (by omega)] at gc
  refine ⟨hC.source_admissible.2.2.1 i hi,
    carry_bounded B U hC.source_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded B U (i+1) hC.source_admissible.2.2.1,
    hC.middle_admissible.2.2.1 i hi,
    carry_bounded G U hC.middle_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded G U i hC.middle_admissible.2.2.1,
    backCarry_bounded G U (i+1) hC.middle_admissible.2.2.1,
    rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [backCarry, idx] using br
  · simpa only [backCarry, idx] using bc
  · simpa only [backCarry, idx] using gr
  · simpa only [backCarry, prev] using gc


/-- The two actual incoming allocations for a small successor offset.
The three components in each arm are correlated, never separate selectors. -/
def SmallIncomingAllocation (A : Nat → Nat) (V i d : Nat) : Prop :=
  (A (i + 1) = d ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
  (A (i + 1) = d + 9 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1)

def NineIncomingWrap (A : Nat → Nat) (V i : Nat) : Prop :=
  A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
    backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1

def OneFollowingCases (A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  (B (i + 1) = 5 ∧ backCarry B U (i + 1 + 1) = 0 ∧
    G (i + 1) = 11 ∧ backCarry G U (i + 1) = 1 ∧
    carry B (i + 1 + 1) = 0 ∧ carry G (i + 1 + 1) = 1 ∧ E (i + 1) = 3 ∧
    A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
  (B (i + 1) = 9 ∧ backCarry B U (i + 1 + 1) = 0 ∧ G (i + 1) = 9 ∧
    carry B (i + 1 + 1) = 1 ∧ carry G (i + 1 + 1) = 1 ∧
    E (i + 1) = backCarry G U (i + 1) ∧
    backCarry G U (i + 1 + 1) = backCarry G U (i + 1) ∧
    SmallIncomingAllocation A V i 4)

structure OneFollowing (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming : IncomingFollowingCell A B V i
  ports : StepPorts B G E U (i + 1)
  incoming_current : A i = 5
  middle_current : G i = 10
  source_back_next : backCarry B U (i + 1) = 0
  cases : OneFollowingCases A B G E V U i
  emitted_cases : E (i + 1) = 0 ∨ E (i + 1) = 1 ∨ E (i + 1) = 3

structure TwoFollowing (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming : IncomingFollowingCell A B V i
  incoming_current : A i = 5
  middle_current : G i = 11
  source_back_next : backCarry B U (i + 1) = 1
  old_correlations : FifteenOneNext B G E U (i + 1)
  old_reset_bound : 4 ≤ E (i + 1) ∧ E (i + 1) ≠ 5 ∧ E (i + 1) ≠ 6
  source_upper : B (i + 1) ≤ 15
  source_cases : B (i + 1) = 10 ∨ B (i + 1) = 12 ∨
    B (i + 1) = 13 ∨ B (i + 1) = 15
  incoming_ten : B (i + 1) = 10 → SmallIncomingAllocation A V i 5
  incoming_twelve : B (i + 1) = 12 → SmallIncomingAllocation A V i 7
  incoming_thirteen : B (i + 1) = 13 → SmallIncomingAllocation A V i 8
  incoming_fifteen : B (i + 1) = 15 → NineIncomingWrap A V i
  emitted_cases : E (i + 1) = 4 ∨ E (i + 1) = 7 ∨ E (i + 1) = 8 ∨
    E (i + 1) = 9 ∨ E (i + 1) = 10

structure ThreeFollowing (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming : IncomingFollowingCell A B V i
  incoming_current : A i = 6
  middle_current : G i = 12
  source_back_next : backCarry B U (i + 1) = 0
  old_correlations : SixteenNext B G E U (i + 1)
  old_reset_bound : E (i + 1) ≠ 9
  source_lower : 6 ≤ B (i + 1)
  source_upper : B (i + 1) ≤ 9
  source_cases : B (i + 1) = 6 ∨ B (i + 1) = 7 ∨
    B (i + 1) = 8 ∨ B (i + 1) = 9
  incoming_six : B (i + 1) = 6 →
    A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0
  incoming_seven : B (i + 1) = 7 → SmallIncomingAllocation A V i 1
  incoming_eight : B (i + 1) = 8 → SmallIncomingAllocation A V i 2
  incoming_nine : B (i + 1) = 9 → SmallIncomingAllocation A V i 3
  emitted_cases : E (i + 1) = 2 ∨ E (i + 1) = 3 ∨ E (i + 1) = 7 ∨
    E (i + 1) = 8 ∨ E (i + 1) = 10 ∨ E (i + 1) = 11 ∨ E (i + 1) = 12

private theorem zero_allocation (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hvalue : B (i + 1) = A i) :
    A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0 := by
  have h := following_small_allocation A B G E V U i 0 hC hD hroom
    (by decide) (by simpa only [Nat.add_zero] using hvalue)
  rcases h with h | h
  · exact h
  · have q := (following_incoming_cell A B G E V U i hC hD hroom).low_quotient
    rcases h with ⟨ha, hl, _⟩
    omega

private theorem one_following_scalar (b r g s a bl gl v : Nat)
    (hb5 : 5 ≤ b) (hb9 : b ≤ 9) (hr : r ≤ 1) (hs : s ≤ 1) (ha : a ≤ 1)
    (hback : 0 = (b + r) / 10) (hbl : bl = (b + 1) / 10)
    (hbg : g + 10 * bl = 2 * b + 1 + r)
    (hhigh : a = (g + s) / 10) (hgl : gl = (g + 1) / 10)
    (hge : v + 10 * (gl + 1) = g + 11 + a) (hv : v ≤ 3) :
    (b = 5 ∧ r = 0 ∧ g = 11 ∧ a = 1 ∧ bl = 0 ∧ gl = 1 ∧ v = 3) ∨
    (b = 9 ∧ r = 0 ∧ g = 9 ∧ bl = 1 ∧ gl = 1 ∧ v = a ∧ s = a) := by
  by_cases hb : b = 9
  · have hr0 : r = 0 := by omega
    have hbl1 : bl = 1 := by omega
    have hg9 : g = 9 := by omega
    have hgl1 : gl = 1 := by omega
    exact Or.inr ⟨hb, hr0, hg9, hbl1, hgl1, by omega, by omega⟩
  · have hbl0 : bl = 0 := by omega
    have hglo : 11 ≤ g := by omega
    have hghi : g ≤ 18 := by omega
    have ha1 : a = 1 := by omega
    have hgl1 : gl = 1 := by omega
    exact Or.inl ⟨by omega, by omega, by omega, ha1, hbl0, hgl1, by omega⟩

/-- E1 retains only the correlated B5/E3 or B9/E0-or-E1 successor.
The reset bound is the existing supplier; the incoming edge supplies
the additional B lower bound and the exact A allocations. -/
theorem one_following_coupled (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (hone : E i = 1) :
    OneFollowing A B G E V U i := by
  have hw := hC.width
  have he := hD.emitted_balance
  have bit := hD.exit.source_next_back_bound
  rw [hone] at he
  have hA5 : A i = 5 := by omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hG10 : G i = 10 := by
    have h := hD.exit.middle_balance
    rw [hone] at h
    omega
  have hsmall := one_reset_next_small E (U + 1) i hR.admissible hR.room
    hR.source_nongrowing hR.first_nongrowing hR.second_nongrowing
    hR.source_low hR.source_back hR.first_low hR.first_back hR.second_low hone hR.whole_low
  have hcell := following_incoming_cell A B G E V U i hC hD hroom
  have hinterval := following_incoming_interval A B G E V U i hC hD hroom
  have p := physical_step_ports B G E U (i + 1) hC.outgoing (by omega) (by omega)
  have br := p.source_back
  rw [hBb0] at br
  have hb9 : B (i + 1) ≤ 9 := by
    have h := p.source_next_back_bound
    omega
  have bl := p.source_low
  rw [hD.exit.source_next_low] at bl
  have bg := p.source_balance
  rw [hD.exit.source_next_low, hBb0, Nat.add_zero] at bg
  have gl := p.middle_low
  rw [hD.exit.middle_next_low] at gl
  have ge := p.middle_balance
  rw [Nat.add_sub_cancel, hD.source_cut.middle_back, hG10,
    hD.exit.middle_next_low] at ge
  have ge' : E (i + 1) + 10 * (carry G (i + 1 + 1) + 1) =
      G (i + 1) + 11 + backCarry G U (i + 1) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using ge
  have hc := one_following_scalar (B (i + 1)) (backCarry B U (i + 1 + 1))
    (G (i + 1)) (backCarry G U (i + 1 + 1)) (backCarry G U (i + 1))
    (carry B (i + 1 + 1)) (carry G (i + 1 + 1)) (E (i + 1))
    (by omega) hb9 p.source_next_back_bound p.middle_next_back_bound p.middle_back_bound
    br bl bg p.middle_back gl ge' hsmall
  have hcases : OneFollowingCases A B G E V U i := by
    rcases hc with h | h
    · rcases h with ⟨hb5, hr0, hg11, ha1, hbl0, hgl1, hv3⟩
      have hin := zero_allocation A B G E V U i hC hD hroom (by omega)
      exact Or.inl ⟨hb5, hr0, hg11, ha1, hbl0, hgl1, hv3, hin⟩
    · rcases h with ⟨hb9', hr0, hg9, hbl1, hgl1, hva, hsa⟩
      have hin := following_small_allocation A B G E V U i 4 hC hD hroom
        (by decide) (by omega)
      exact Or.inr ⟨hb9', hr0, hg9, hbl1, hgl1, hva, hsa, hin⟩
  have hv : E (i + 1) = 0 ∨ E (i + 1) = 1 ∨ E (i + 1) = 3 := by
    rcases hc with h | h
    · exact Or.inr (Or.inr h.2.2.2.2.2.2)
    · have hbit := p.middle_back_bound
      have hvalue := h.2.2.2.2.2.1
      omega
  exact ⟨hcell, p, hA5, hG10, hBb0, hcases, hv⟩

/-- Incoming X cuts the old seven E2 successor families down to four.
The complete old quotient record is retained together with each actual
incoming allocation and the genuine upper-endpoint source-nine wrap. -/
theorem two_following_coupled (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (htwo : E i = 2) :
    TwoFollowing A B G E V U i := by
  have hw := hC.width
  have he := hD.emitted_balance
  have bit := hD.exit.source_next_back_bound
  rw [htwo] at he
  have hA5 : A i = 5 := by omega
  have hBb1 : backCarry B U (i + 1) = 1 := by omega
  have hG11 : G i = 11 := by
    have h := hD.exit.middle_balance
    rw [htwo] at h
    omega
  have hOld := fifteen_one_following B G E U (i + 1) hC.outgoing
    (by omega) (by omega) hD.exit.source_next_low hBb1
    (by simpa only [Nat.add_sub_cancel] using hG11) hD.exit.middle_next_low
    (by simpa only [Nat.add_sub_cancel] using hD.source_cut.middle_back)
    (by simpa only [Nat.add_sub_cancel] using hR)
    (by simpa only [Nat.add_sub_cancel] using htwo)
  have hcell := following_incoming_cell A B G E V U i hC hD hroom
  have hinterval := following_incoming_interval A B G E V U i hC hD hroom
  have hb15 : B (i + 1) ≤ 15 := by omega
  have hr := hOld.2.1.source_next_back_bound
  have hcases : (B (i + 1) = 10 ∨ B (i + 1) = 12 ∨
      B (i + 1) = 13 ∨ B (i + 1) = 15) ∧
      (E (i + 1) = 4 ∨ E (i + 1) = 7 ∨ E (i + 1) = 8 ∨
        E (i + 1) = 9 ∨ E (i + 1) = 10) := by
    rcases hOld.2.2.2 with h | h | h | h | h | h | h
    · rcases h with ⟨hb, _, _, _, _, hv⟩
      exact ⟨Or.inl hb, Or.inl hv⟩
    · rcases h with ⟨hb, _, _, _, hv⟩
      exact ⟨Or.inr (Or.inl hb), by omega⟩
    · rcases h with ⟨hb, _, _, _, hv⟩
      exact ⟨Or.inr (Or.inr (Or.inl hb)), by omega⟩
    · rcases h with ⟨hb, _, _, _, _, hv⟩
      exact ⟨Or.inr (Or.inr (Or.inr hb)), Or.inl hv⟩
    · have hb := h.1; omega
    · have hb := h.1; omega
    · have hb := h.1; omega
  refine ⟨hcell, hA5, hG11, hBb1, hOld.2, hOld.1, hb15, hcases.1,
    ?_, ?_, ?_, ?_, hcases.2⟩
  · intro hb
    exact following_small_allocation A B G E V U i 5 hC hD hroom (by decide) (by omega)
  · intro hb
    exact following_small_allocation A B G E V U i 7 hC hD hroom (by decide) (by omega)
  · intro hb
    exact following_small_allocation A B G E V U i 8 hC hD hroom (by decide) (by omega)
  · intro hb
    exact following_maximal_allocation A B G E V U i hC hD hroom (by omega)

/-- Incoming X removes every B≤5 successor from E3. The remaining
B6/7/8/9 families retain the old true ports, both G-nine reflected
orientations, and both permitted incoming coefficient allocations. -/
theorem three_following_coupled (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (hthree : E i = 3) :
    ThreeFollowing A B G E V U i := by
  have hw := hC.width
  have he := hD.emitted_balance
  have bit := hD.exit.source_next_back_bound
  rw [hthree] at he
  have hA6 : A i = 6 := by omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hG12 : G i = 12 := by
    have h := hD.exit.middle_balance
    rw [hthree] at h
    omega
  have hOld := sixteen_following B G E U (i + 1) hC.outgoing
    (by omega) (by omega) hD.exit.source_next_low hBb0
    (by simpa only [Nat.add_sub_cancel] using hG12) hD.exit.middle_next_low
    (by simpa only [Nat.add_sub_cancel] using hD.source_cut.middle_back)
    (by simpa only [Nat.add_sub_cancel] using hR)
    (by simpa only [Nat.add_sub_cancel] using hthree)
  have hcell := following_incoming_cell A B G E V U i hC hD hroom
  have hinterval := following_incoming_interval A B G E V U i hC hD hroom
  have hb6 : 6 ≤ B (i + 1) := by omega
  have br := hOld.2.1.source_back
  rw [hBb0] at br
  have hr := hOld.2.1.source_next_back_bound
  have ha := hOld.2.1.middle_back_bound
  have hb9 : B (i + 1) ≤ 9 := by omega
  have hbcases : B (i + 1) = 6 ∨ B (i + 1) = 7 ∨
      B (i + 1) = 8 ∨ B (i + 1) = 9 := by omega
  have hv : E (i + 1) = 2 ∨ E (i + 1) = 3 ∨ E (i + 1) = 7 ∨
      E (i + 1) = 8 ∨ E (i + 1) = 10 ∨ E (i + 1) = 11 ∨ E (i + 1) = 12 := by
    rcases hOld.2.2 with h | h | h | h
    · have hb := h.1; omega
    · have hb := h.1; omega
    · rcases h with ⟨_, hb8, _, _, _, _, hemit, hseven⟩
      have hc : B (i + 1) = 6 ∨ B (i + 1) = 7 ∨ B (i + 1) = 8 := by omega
      rcases hc with h6 | h7 | h8
      · omega
      · have hr1 := hseven h7
        omega
      · omega
    · rcases h with ⟨_, _, _, _, _, hemit, _⟩
      omega
  refine ⟨hcell, hA6, hG12, hBb0, hOld.2, hOld.1, hb6, hb9, hbcases,
    ?_, ?_, ?_, ?_, hv⟩
  · intro hb
    exact zero_allocation A B G E V U i hC hD hroom (by omega)
  · intro hb
    exact following_small_allocation A B G E V U i 1 hC hD hroom (by decide) (by omega)
  · intro hb
    exact following_small_allocation A B G E V U i 2 hC hD hroom (by decide) (by omega)
  · intro hb
    exact following_small_allocation A B G E V U i 3 hC hD hroom (by decide) (by omega)


/-- A growing incoming row cannot sustain these two reflected-one ports.
The previous A coefficient is part of the cut, not a selected new row. -/
structure LockedIncomingNine (A B : Nat → Nat) (V U i : Nat) : Prop where
  incoming_low : carry A i = 0
  incoming_back : backCarry A V i = 1
  previous_incoming : A (i - 1) = 9
  source_back : backCarry B U i = 1

private theorem row_backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

/-- The complete physical transition is forced, for every valid index.
The reflected B port forces its coefficient to nine, and the incoming
growing equation then forces A-nine with zero low carry again. -/
theorem locked_nine_step (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V)
    (hs : LockedIncomingNine A B V U i) :
    LockedIncomingNine A B V U (i + 1) ∧ A i = 9 ∧ B i = 9 := by
  have hw := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have ab := ha.2.2.1 i hi
  have abit := backCarry_bounded A V (i + 1) ha.2.2.1
  have bbit := backCarry_bounded B U (i + 1) hb.2.2.1
  have hp := row_backward A V (i - 1) ha (by omega)
  have ip : i - 1 + 1 = i := by omega
  rw [ip, hs.previous_incoming, hs.incoming_back] at hp
  have hp1 : backCarry A V (i - 1) = 1 := hp
  have q : carry A (i + 1) = A i / 10 := by
    change (A i + carry A i) / 10 = A i / 10
    rw [hs.incoming_low, Nat.add_zero]
  have qbounds := quotient_bounds (A i) (carry A (i + 1)) q
  have he := next_column_overflow_interior A V i hi0 hi
    ha.2.2.2.1 hC.incoming_growing
  rw [hC.incoming_columns i (by omega)] at he
  have irev : V - i + 1 = V - (i - 1) := by omega
  rw [irev] at he
  change B i + 10 * (carry A (i + 1) + backCarry A V (i - 1)) =
    A i + A (i - 1) + carry A i + backCarry A V i at he
  rw [hp1, hs.previous_incoming, hs.incoming_low, hs.incoming_back] at he
  have balance : B i + 10 * carry A (i + 1) = A i := by omega
  have bsmall : B i ≤ 9 := by omega
  have br := row_backward B U i hb (by omega)
  rw [hs.source_back] at br
  have brbounds := quotient_bounds (B i + backCarry B U (i + 1)) 1 br
  have hB9 : B i = 9 := by omega
  have hBn : backCarry B U (i + 1) = 1 := by omega
  have hAl : carry A (i + 1) = 0 := by omega
  have hA9 : A i = 9 := by omega
  have ar := row_backward A V i ha hi
  rw [hs.incoming_back, hA9] at ar
  have arbounds := quotient_bounds (9 + backCarry A V (i + 1)) 1 ar
  have hAn : backCarry A V (i + 1) = 1 := by omega
  refine ⟨⟨hAl, hAn, ?_, hBn⟩, hA9, hB9⟩
  simpa only [Nat.add_sub_cancel] using hA9

/-- This is an arbitrary finite continuation theorem, not a bounded
column catalogue. Every cut and both paired coefficients are retained. -/
theorem locked_nine_walk (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hs : LockedIncomingNine A B V U a) (hroom : a + n ≤ V) :
    LockedIncomingNine A B V U (a + n) ∧
      (∀ i, a ≤ i → i < a + n →
        LockedIncomingNine A B V U i ∧ A i = 9 ∧ B i = 9) := by
  revert hroom
  induction n with
  | zero =>
      intro hroom
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'
        omega
  | succ n ih =>
      intro hroom
      obtain ⟨hcut, hprior⟩ := ih (by omega)
      obtain ⟨hnext, hA9, hB9⟩ := locked_nine_step A B G E V U (a + n)
        hC (by omega) (by omega) hcut
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro i hi hi'
        by_cases hlt : i < a + n
        · exact hprior i hi hlt
        · have heq : i = a + n := by omega
          simpa only [heq] using
            (show LockedIncomingNine A B V U (a + n) ∧ A (a + n) = 9 ∧ B (a + n) = 9 from
              ⟨hcut, hA9, hB9⟩)

/-- The forced ray would reach the SAME growing endpoint with carry zero.
No independent width, terminal coefficient, or room selector is assumed. -/
theorem no_locked_nine (A B G E : Nat → Nat) (V U a : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a) (ha : a ≤ V) :
    ¬ LockedIncomingNine A B V U a := by
  intro hs
  have hcut := (locked_nine_walk A B G E V U a (V - a) hC ha0 hs (by omega)).1
  have idx : a + (V - a) = V := by omega
  have hzero : carry A V = 0 := by
    simpa only [idx] using hcut.incoming_low
  have hg := hC.incoming_growing
  omega

/-- The formerly open E0-then-E1 arm is incompatible with the actual
incoming growing row. Its first cut is exactly the forbidden uniform ray;
the E0-then-E0 branch and its reversed nine language remain intact. -/
theorem zero_successor_zero (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) : E (i + 1) = 0 := by
  have hn := zero_departure_next A B G E V U i hC hD hroom hzero
  have hb := hn.output_bound
  by_cases hz : E (i + 1) = 0
  · exact hz
  · have h1 : E (i + 1) = 1 := by omega
    have hB1 : backCarry B U (i + 1 + 1) = 1 := by
      have h := hn.output_next
      omega
    have hs : LockedIncomingNine A B V U (i + 1 + 1) :=
      ⟨hn.incoming_low_after, hn.incoming_back_after,
        by simpa only [Nat.add_sub_cancel] using hn.incoming_next, hB1⟩
    exact False.elim (no_locked_nine A B G E V U (i + 1 + 1) hC
      (by omega) (by omega) hs)

#print axioms following_incoming_cell
#print axioms following_incoming_interval
#print axioms following_small_allocation
#print axioms following_maximal_allocation
#print axioms one_following_coupled
#print axioms two_following_coupled
#print axioms three_following_coupled
#print axioms locked_nine_step
#print axioms locked_nine_walk
#print axioms no_locked_nine
#print axioms zero_successor_zero

end Direct196Nongrowth.KFourUnitFourSmallCouplingCore

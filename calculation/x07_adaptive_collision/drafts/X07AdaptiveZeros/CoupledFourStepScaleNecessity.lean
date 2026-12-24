import P196.X07AdaptiveZeros.CoupledRankMaskedFourStepWitness
import P196.X07AdaptiveZeros.CoupledThreeStepScaleNecessity

/-!
A fixed-table scale obstruction restricted to three prior actual images,
four saved source masks, and one persistent live zero gap. The displayed
physical witness supplies all five canonical rows of one ordinary orbit.
No regular-seed reachability or alternative-table optimality is asserted.
-/
namespace X07AdaptiveZeros.CoupledFourStepScaleNecessity
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets SevenColumnProjection
open CoupledPhysicalScaleNecessity CoupledRank FrontFourClock
open CoupledRankMaskedFourStepWitness

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The budget is tested at a third actual image. All five canonical
representations belong to the same ordinary integer and four additions.
Every source passes the saved prefix mask, and one nonempty zero gap
is tracked through the three preceding steps. -/
def CanonicalFourStepMaskedLiveBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ (m : Nat) (d0 d1 d2 d3 d4 q0 q1 q2 q : Nat → Nat)
      (L0 L1 L2 L : Nat) (p0 p1 p2 p : Nat×Nat),
    0<m →
    DecimalDigits.Canonical m d0 L0 →
    (∀ i, i<L0 → columnSum d0 L0 i=q0 i) →
    ¬Lychrel196.Palindrome m →
    Admissible L0 q0 →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q0 3) →
    Band q0 p0.1 p0.2 0 →
    p0.1<p0.2 →
    DecimalDigits.Canonical (Lychrel196.step m) d1 L1 →
    (∀ i, i<L1 → columnSum d1 L1 i=q1 i) →
    ¬Lychrel196.Palindrome (Lychrel196.step m) →
    Admissible L1 q1 →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q1 3) →
    L1=nextWidth q0 L0 →
    p1=gapStep q0 L0 p0 →
    Band q1 p1.1 p1.2 0 →
    p1.1<p1.2 →
    DecimalDigits.Canonical (Lychrel196.step (Lychrel196.step m)) d2 L2 →
    (∀ i, i<L2 → columnSum d2 L2 i=q2 i) →
    ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step m)) →
    Admissible L2 q2 →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q2 3) →
    L2=nextWidth q1 L1 →
    p2=gapStep q1 L1 p1 →
    Band q2 p2.1 p2.2 0 →
    p2.1<p2.2 →
    DecimalDigits.Canonical
      (Lychrel196.step (Lychrel196.step (Lychrel196.step m))) d3 L →
    (∀ i, i<L → columnSum d3 L i=q i) →
    ¬Lychrel196.Palindrome
      (Lychrel196.step (Lychrel196.step (Lychrel196.step m))) →
    Admissible L q →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) →
    L=nextWidth q2 L2 →
    p=gapStep q2 L2 p2 →
    Band q p.1 p.2 0 →
    p.1<p.2 →
    DecimalDigits.Canonical
      (Lychrel196.step (Lychrel196.step (Lychrel196.step (Lychrel196.step m)))) d4
        (nextWidth q L) →
    (∀ i, i<nextWidth q L →
      columnSum d4 (nextWidth q L) i=nextColumns q L i) →
    4≤p.1 → p.2+3<L →
    (gapStep q L p).1<(gapStep q L p).2 →
    weight*(2*gapLength p)+
      liveFrontFourBoundaryPotential F (nextColumns q L) (gapStep q L p) ≤
      weight*(2*gapLength (gapStep q L p))+
        liveFrontFourBoundaryPotential F q p+
          (allowance+allowance)*carry q L

theorem four_step_budget_of_canonical_masked (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : CanonicalMaskedLiveBudget weight allowance F) :
    CanonicalFourStepMaskedLiveBudget weight allowance F := by
  intro m d0 d1 d2 d3 d4 q0 q1 q2 q L0 L1 L2 L p0 p1 p2 p hm
    _hc0 _hr0 _hp0 _ha0 _hmask0 _hz0 _hlive0
    _hc1 _hr1 _hp1 _ha1 _hmask1 _hwidth1 _hgap1 _hz1 _hlive1
    _hc2 _hr2 _hp2 _ha2 _hmask2 _hwidth2 _hgap2 _hz2 _hlive2
    hc3 hr3 hp3 ha3 hmask3 _hwidth3 _hgap3 hz3 _hlive3
    hc4 hr4 hlo hhi _hlive4
  have hpositive : ∀ n : Nat, 0<n → 0<Lychrel196.step n := by
    intro n hn
    unfold Lychrel196.step
    omega
  exact h (Lychrel196.step (Lychrel196.step (Lychrel196.step m))) d3 d4 q L p
    (hpositive _ (hpositive _ (hpositive _ hm)))
    hc3 hr3 hp3 hc4 hr4 ha3 hlo hhi hz3 hmask3

/-- The all-four-masked witness belongs to the restricted domain with
three prior actual images and the one gap
(7,13) -> (7,13) -> (7,13) -> (8,12) -> (9,12). -/
theorem four_step_witness_budget_necessary (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : CanonicalFourStepMaskedLiveBudget weight allowance F) :
    weight+F 3 5 1 7 8 2≤F 12 2 1 6 2 0+allowance := by
  obtain ⟨n,d0,d1,d2,d3,d4,hn,hcan0,hrep0,hnp0,hcan1,hrep1,hnp1,
    hcan2,hrep2,hnp2,hcan3,hrep3,hnp3,hcan4,hrep4⟩ :=
      canonical_four_step_realized
  have hnext : DecimalDigits.Canonical
      (Lychrel196.step (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))) d4
      (nextWidth criticalColumns 60) := by
    rw [critical_next_width]
    exact hcan4
  have hnextrep : ∀ i, i<nextWidth criticalColumns 60 →
      columnSum d4 (nextWidth criticalColumns 60) i=
        nextColumns criticalColumns 60 i := by
    rw [critical_next_width]
    exact hrep4
  have hb := h n d0 d1 d2 d3 d4
    earliestColumns initialColumns middleColumns criticalColumns
    60 60 60 60 (7,13) (7,13) (7,13) (8,12)
    hn hcan0 hrep0 hnp0 earliest_admissible prefix_masks.1 earliest_band
    (by decide) hcan1 hrep1 hnp1 initial_admissible prefix_masks.2.1
    preliminary_step.2.1.symm gap_history.1.symm initial_band (by decide)
    hcan2 hrep2 hnp2 middle_admissible prefix_masks.2.2.1
    first_step.2.1.symm gap_history.2.1.symm middle_band (by decide)
    hcan3 hrep3 hnp3 critical_admissible prefix_masks.2.2.2
    second_step.2.1.symm gap_history.2.2.1.symm critical_band (by decide)
    hnext hnextrep (by decide) (by decide)
    (by rw [critical_gap]; decide)
  have hsource : liveFrontFourBoundaryPotential F criticalColumns (8,12)=
      F 12 2 1 6 2 0+F 12 2 1 6 2 0 := by
    rfl
  have h0 : afterColumns 0=3 :=
    congrArg (fun z : Nat×Nat => z.1) critical_outer_transition
  have h1 : afterColumns 1=5 :=
    congrArg (fun z : Nat×Nat => z.2) critical_outer_transition
  have hleft := congrArg
    (fun z : Nat×Nat×Nat×Nat => F 3 5 z.1 z.2.1 z.2.2.1 z.2.2.2)
    critical_front_transitions.1
  have hright := congrArg
    (fun z : Nat×Nat×Nat×Nat => F 3 5 z.1 z.2.1 z.2.2.1 z.2.2.2)
    critical_front_transitions.2
  dsimp only at hleft hright
  have htarget : liveFrontFourBoundaryPotential F afterColumns (9,12)=
      F 3 5 1 7 8 2+F 3 5 1 7 8 2 := by
    change (if 9<12 then
      F (afterColumns 0) (afterColumns 1) (afterColumns 8) (afterColumns 7)
        (afterColumns 6) (afterColumns 5)+
      F (afterColumns 0) (afterColumns 1) (afterColumns 12) (afterColumns 13)
        (afterColumns 14) (afterColumns 15)
      else 0)=F 3 5 1 7 8 2+F 3 5 1 7 8 2
    rw [if_pos (by decide),h0,h1,hleft,hright]
  rw [critical_gap,critical_carries.1] at hb
  change weight*8+liveFrontFourBoundaryPotential F afterColumns (9,12)≤
    weight*6+liveFrontFourBoundaryPotential F criticalColumns (8,12)+
      (allowance+allowance)*1 at hb
  rw [hsource,htarget] at hb
  omega

/-- Three prior actual images, all four saved source masks and a
persistent live gap still force scale at least61 for the same fixed H/R
tables. The existing t=2 table-entry theorems are used unchanged. -/
theorem fixed_tables_four_step_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : CanonicalFourStepMaskedLiveBudget (3*K) allowance
      (scaledClockPotential K)) :
    61≤K := by
  have h := four_step_witness_budget_necessary
    (3*K) allowance (scaledClockPotential K) hbudget
  dsimp only [scaledClockPotential,clockAdjusted] at h
  have hclockOld : outerPotential 12=1 := by decide
  have hclockNext : outerPotential 3=0 := by decide
  have ht := CoupledThreeStepScaleNecessity.history_barrier_table_values
  have hr0 := (CoupledThreeStepScaleNecessity.history_barrier_ranks_uniform 2 0).1
  have hr1 := (CoupledThreeStepScaleNecessity.history_barrier_ranks_uniform 5 2).2
  rw [hclockOld,hclockNext,ht.1,ht.2.1,hr0,hr1] at h
  omega

theorem fixed_tables_four_step_clock_scale_lower_bound (K : Nat) (hK : 1≤K)
    (hbudget : CanonicalFourStepMaskedLiveBudget (3*K) (7*K-2)
      (scaledClockPotential K)) :
    61≤K := by
  exact fixed_tables_four_step_scale_lower_bound K (7*K-2) (by omega) hbudget

#print axioms four_step_budget_of_canonical_masked
#print axioms four_step_witness_budget_necessary
#print axioms fixed_tables_four_step_scale_lower_bound
#print axioms fixed_tables_four_step_clock_scale_lower_bound
end X07AdaptiveZeros.CoupledFourStepScaleNecessity

import P196.X07AdaptiveZeros.CoupledRankThreeStepWitness
import P196.X07AdaptiveZeros.CoupledPhysicalScaleNecessity

/-!
The fixed-table scale obstruction persists after TWO actual prior ordinary
images, with all three saved prefix masks and one tracked zero gap.
The critical frontier is (1,6,2,0), distinct from the coefficient-one
configuration excluded by CriticalFrontHistory.

Only two entries of the existing potential/rank tables are evaluated.
No reachability from a regular seed, alternative-table optimality, or
unbounded backward-history assertion is made.
-/
namespace X07AdaptiveZeros.CoupledThreeStepScaleNecessity
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets SevenColumnProjection
open CoupledRankThreeStepWitness CoupledPhysicalScaleNecessity
open CoupledRank FrontFourClock

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The budget is tested only at a second actual image. Every row is a
complete canonical representation from one ordinary integer. The same
nonempty zero gap is tracked through both preceding steps, and each of
the three source rows passes the saved width-three mask. -/
def CanonicalThreeStepMaskedLiveBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ (m : Nat) (d0 d1 d2 d3 q0 q1 q : Nat → Nat)
      (L0 L1 L : Nat) (p0 p1 p : Nat×Nat),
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
    DecimalDigits.Canonical (Lychrel196.step (Lychrel196.step m)) d2 L →
    (∀ i, i<L → columnSum d2 L i=q i) →
    ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step m)) →
    Admissible L q →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) →
    L=nextWidth q1 L1 →
    p=gapStep q1 L1 p1 →
    Band q p.1 p.2 0 →
    p.1<p.2 →
    DecimalDigits.Canonical
      (Lychrel196.step (Lychrel196.step (Lychrel196.step m))) d3
        (nextWidth q L) →
    (∀ i, i<nextWidth q L →
      columnSum d3 (nextWidth q L) i=nextColumns q L i) →
    4≤p.1 → p.2+3<L →
    (gapStep q L p).1<(gapStep q L p).2 →
    weight*(2*gapLength p)+
      liveFrontFourBoundaryPotential F (nextColumns q L) (gapStep q L p) ≤
      weight*(2*gapLength (gapStep q L p))+
        liveFrontFourBoundaryPotential F q p+
          (allowance+allowance)*carry q L

theorem three_step_budget_of_canonical_masked (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : CanonicalMaskedLiveBudget weight allowance F) :
    CanonicalThreeStepMaskedLiveBudget weight allowance F := by
  intro m d0 d1 d2 d3 q0 q1 q L0 L1 L p0 p1 p hm
    _hc0 _hr0 _hp0 _ha0 _hmask0 _hz0 _hlive0
    _hc1 _hr1 _hp1 _ha1 _hmask1 _hwidth1 _hgap1 _hz1 _hlive1
    hc2 hr2 hp2 ha2 hmask2 _hwidth2 _hgap2 hz2 _hlive2
    hc3 hr3 hlo hhi _hlive3
  have hm1 : 0<Lychrel196.step m := by
    unfold Lychrel196.step
    omega
  have hm2 : 0<Lychrel196.step (Lychrel196.step m) := by
    unfold Lychrel196.step
    omega
  exact h (Lychrel196.step (Lychrel196.step m)) d2 d3 q L p
    hm2 hc2 hr2 hp2 hc3 hr3 ha2 hlo hhi hz2 hmask2

/-- Two exact table entries; the zero rank indices also eliminate all
dependence on the other outer coefficient and fourth frontier entry. -/
theorem history_barrier_table_values :
    frontTripleWidthPotential 12 1 6 2=0 ∧
      frontTripleWidthPotential 3 1 7 8=2 ∧
      rankIndex 12 1 6 2=0 ∧ rankBase 12 1 6 2=0 ∧
      rankIndex 3 1 7 8=0 ∧ rankBase 3 1 7 8=121 := by
  decide +kernel

theorem history_barrier_ranks_uniform (b v : Nat) :
    globalRank 12 1 6 2 b v=0 ∧ globalRank 3 1 7 8 b v=121 := by
  obtain ⟨_,_,hi0,hb0,hi1,hb1⟩ := history_barrier_table_values
  simp only [globalRank,hi0,hb0,hi1,hb1,local_rank_zero,Nat.add_zero,and_self]

/-- The complete three-step witness belongs to the restricted domain,
with one gap (7,13) -> (7,13) -> (8,12) -> (9,12). Both physical fronts
therefore impose the same scalar necessary inequality. -/
theorem three_step_witness_budget_necessary (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : CanonicalThreeStepMaskedLiveBudget weight allowance F) :
    weight+F 3 5 1 7 8 2≤F 12 2 1 6 2 0+allowance := by
  obtain ⟨n,d0,d1,d2,d3,hn,hcan0,hrep0,hnp0,hcan1,hrep1,hnp1,
    hcan2,hrep2,hnp2,hcan3,hrep3⟩ := canonical_three_step_realized
  have hnext : DecimalDigits.Canonical
      (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) d3
      (nextWidth criticalColumns 60) := by
    rw [critical_next_width]
    exact hcan3
  have hnextrep : ∀ i, i<nextWidth criticalColumns 60 →
      columnSum d3 (nextWidth criticalColumns 60) i=
        nextColumns criticalColumns 60 i := by
    rw [critical_next_width]
    exact hrep3
  have hb := h n d0 d1 d2 d3 initialColumns middleColumns criticalColumns
    60 60 60 (7,13) (7,13) (8,12)
    hn hcan0 hrep0 hnp0 initial_admissible prefix_masks.1 initial_band
    (by decide) hcan1 hrep1 hnp1 middle_admissible prefix_masks.2.1
    first_step.2.1.symm gap_history.1.symm middle_band (by decide)
    hcan2 hrep2 hnp2 critical_admissible prefix_masks.2.2
    second_step.2.1.symm gap_history.2.1.symm critical_band (by decide)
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

/-- Even requiring two prior actual images, all three saved prefix masks,
and a single persistent live gap does not lower the scale of the fixed
tables below61. This statement does not concern different tables. -/
theorem fixed_tables_three_step_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : CanonicalThreeStepMaskedLiveBudget (3*K) allowance
      (scaledClockPotential K)) :
    61≤K := by
  have h := three_step_witness_budget_necessary
    (3*K) allowance (scaledClockPotential K) hbudget
  dsimp only [scaledClockPotential,clockAdjusted] at h
  have hclockOld : outerPotential 12=1 := by decide
  have hclockNext : outerPotential 3=0 := by decide
  have ht := history_barrier_table_values
  have hr0 := (history_barrier_ranks_uniform 2 0).1
  have hr1 := (history_barrier_ranks_uniform 5 2).2
  rw [hclockOld,hclockNext,ht.1,ht.2.1,hr0,hr1] at h
  omega

theorem fixed_tables_three_step_clock_scale_lower_bound (K : Nat) (hK : 1≤K)
    (hbudget : CanonicalThreeStepMaskedLiveBudget (3*K) (7*K-2)
      (scaledClockPotential K)) :
    61≤K := by
  exact fixed_tables_three_step_scale_lower_bound K (7*K-2) (by omega) hbudget

#print axioms three_step_budget_of_canonical_masked
#print axioms history_barrier_table_values
#print axioms history_barrier_ranks_uniform
#print axioms three_step_witness_budget_necessary
#print axioms fixed_tables_three_step_scale_lower_bound
#print axioms fixed_tables_three_step_clock_scale_lower_bound
end X07AdaptiveZeros.CoupledThreeStepScaleNecessity

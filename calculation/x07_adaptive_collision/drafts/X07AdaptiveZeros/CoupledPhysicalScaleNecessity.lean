import P196.X07AdaptiveZeros.CoupledRankPhysicalWitness
import P196.X07AdaptiveZeros.CoupledRankOuterScaleBarrier
import P196.X07AdaptiveZeros.CoupledRankBudget

/-!
A necessary scale for the fixed coupled tables even when a budget is
required only on complete canonical physical steps with the saved outer
prefix mask. The single witness supplies both frontier windows, their
shared zero gap, and canonical source/successor representations.

The accepted uniform local scale obstruction is reused after specialization
of the actual live-gap inequality. No rank table, graph, or normalization is
recomputed. The quantified domain contains arbitrary ordinary integers;
it is not asserted to be reached by a regular seed.
-/
namespace X07AdaptiveZeros.CoupledPhysicalScaleNecessity
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets SevenColumnProjection
open CoupledRankPhysicalWitness CoupledRank FrontFourClock

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The existing live-gap inequality restricted to complete actual
canonical steps. Both digit representations, all source admissibility
and spatial hypotheses, and the saved prefix membership remain explicit.
No independent frontier or outer carry is supplied. -/
def CanonicalMaskedLiveBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ (n : Nat) (d e q : Nat → Nat) (L : Nat) (p : Nat×Nat),
    0<n →
    DecimalDigits.Canonical n d L →
    (∀ i, i<L → columnSum d L i=q i) →
    ¬Lychrel196.Palindrome n →
    DecimalDigits.Canonical (Lychrel196.step n) e (nextWidth q L) →
    (∀ i, i<nextWidth q L →
      columnSum e (nextWidth q L) i=nextColumns q L i) →
    Admissible L q →
    4≤p.1 → p.2+3<L →
    Band q p.1 p.2 0 →
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) →
    weight*(2*gapLength p)+
      liveFrontFourBoundaryPotential F (nextColumns q L) (gapStep q L p) ≤
      weight*(2*gapLength (gapStep q L p))+
        liveFrontFourBoundaryPotential F q p+
          (allowance+allowance)*carry q L

/-- The accepted generic physical live step supplies this restricted
interface directly whenever the full finite budget is available. -/
theorem canonical_masked_live_of_front_four_budget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : FrontFourBudget weight allowance F) :
    CanonicalMaskedLiveBudget weight allowance F := by
  intro n d e q L p _hn _hcan _hrep _hnp _hnext _hnextrep ha hlo hhi hz _hmask
  exact live_front_four_potential_step weight allowance F h q L p ha hlo hhi hz

/-- One physical step with two identical front windows already forces
this scalar inequality. The canonical successor is the same integer
step that supplies nextColumns, and the zero interval remains live. -/
theorem physical_witness_budget_necessary (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (h : CanonicalMaskedLiveBudget weight allowance F) :
    weight+F 3 4 1 7 7 1≤F 12 1 1 6 1 0+allowance := by
  obtain ⟨n,d,e,hn,hcan,hrep,hnp,hnext,hnextrep⟩ := canonical_step_realized
  have hnext' : DecimalDigits.Canonical (Lychrel196.step n) e
      (nextWidth columns 60) := by
    rw [actual_next_width]
    exact hnext
  have hnextrep' : ∀ i, i<nextWidth columns 60 →
      columnSum e (nextWidth columns 60) i=nextColumns columns 60 i := by
    rw [actual_next_width]
    exact hnextrep
  have hb := h n d e columns 60 (8,12) hn hcan hrep hnp hnext' hnextrep'
    source_admissible (by decide) (by decide) source_band source_outer_mask
  have hsource : liveFrontFourBoundaryPotential F columns (8,12)=
      F 12 1 1 6 1 0+F 12 1 1 6 1 0 := by
    rfl
  have h0 : afterColumns 0=3 :=
    congrArg (fun z : Nat×Nat => z.1) actual_outer_transition
  have h1 : afterColumns 1=4 :=
    congrArg (fun z : Nat×Nat => z.2) actual_outer_transition
  have hleft := congrArg
    (fun z : Nat×Nat×Nat×Nat => F 3 4 z.1 z.2.1 z.2.2.1 z.2.2.2)
    actual_front_transitions.1
  have hright := congrArg
    (fun z : Nat×Nat×Nat×Nat => F 3 4 z.1 z.2.1 z.2.2.1 z.2.2.2)
    actual_front_transitions.2
  dsimp only at hleft hright
  have htarget : liveFrontFourBoundaryPotential F afterColumns (9,12)=
      F 3 4 1 7 7 1+F 3 4 1 7 7 1 := by
    change (if 9<12 then
      F (afterColumns 0) (afterColumns 1) (afterColumns 8) (afterColumns 7)
        (afterColumns 6) (afterColumns 5)+
      F (afterColumns 0) (afterColumns 1) (afterColumns 12) (afterColumns 13)
        (afterColumns 14) (afterColumns 15)
      else 0)=F 3 4 1 7 7 1+F 3 4 1 7 7 1
    rw [if_pos (by decide),h0,h1,hleft,hright]
  rw [actual_gap,actual_carries.1] at hb
  change weight*8+liveFrontFourBoundaryPotential F afterColumns (9,12)≤
    weight*6+liveFrontFourBoundaryPotential F columns (8,12)+
      (allowance+allowance)*1 at hb
  rw [hsource,htarget] at hb
  omega

/-- The same fixed H and R tables as rankPotential, with only their
natural scale parameter varied. The existing outer clock is unchanged. -/
def scaledClockPotential (K : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  clockAdjusted (fun a b p f t v =>
    K*frontTripleWidthPotential a p f t+globalRank a p f t b v)

theorem scale_sixty_one_is_current :
    scaledClockPotential 61=CoupledRankBudget.clockPotential := by
  rfl

/-- Even on complete canonical steps satisfying the saved outer mask,
the fixed clock-adjusted table requires scale at least61 when its
weight and allowance follow the existing strict-clock conversion. -/
theorem fixed_tables_physical_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : CanonicalMaskedLiveBudget (3*K) allowance (scaledClockPotential K)) :
    61≤K := by
  have h := physical_witness_budget_necessary
    (3*K) allowance (scaledClockPotential K) hbudget
  dsimp only [scaledClockPotential,clockAdjusted] at h
  have hclockOld : outerPotential 12=1 := by decide
  have hclockNext : outerPotential 3=0 := by decide
  rw [hclockOld,hclockNext] at h
  apply fixed_candidate_strict_scale_lower_bound_any_outer K 1 1 (by decide) (by decide)
  change (3*K)*1+
      (K*frontTripleWidthPotential 3 1 7 7+globalRank 3 1 7 7 4 1)+1≤
    K*frontTripleWidthPotential 12 1 6 1+globalRank 12 1 6 1 1 0+(7*K)*1
  omega

/-- The usual positive-scale allowance7K-2 is an immediate specialization.
This excludes lowering the scale by imposing only one-step physical
coherence and the saved outer prefix filter. It makes no history claim. -/
theorem fixed_tables_physical_clock_scale_lower_bound (K : Nat) (hK : 1≤K)
    (hbudget : CanonicalMaskedLiveBudget (3*K) (7*K-2) (scaledClockPotential K)) :
    61≤K := by
  exact fixed_tables_physical_scale_lower_bound K (7*K-2) (by omega) hbudget

#print axioms canonical_masked_live_of_front_four_budget
#print axioms physical_witness_budget_necessary
#print axioms scale_sixty_one_is_current
#print axioms fixed_tables_physical_scale_lower_bound
#print axioms fixed_tables_physical_clock_scale_lower_bound
end X07AdaptiveZeros.CoupledPhysicalScaleNecessity

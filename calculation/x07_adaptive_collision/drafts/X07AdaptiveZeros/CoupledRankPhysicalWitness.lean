import P196.X07AdaptiveZeros.FrontFourActual
import P196.X07AdaptiveZeros.RegularPredecessorShape
import P196.X07AdaptiveZeros.OuterTwelveAllowed

/-!
One complete physical word realizes the outer-12 rank-jump configuration
at both sides of the same zero gap. All three external inputs are carries
of that word. The accepted physical transitions are reused, and the
existing realization theorem supplies canonical ordinary integers.
This is one-step coherence, not reachability from a regular seed.
-/
namespace X07AdaptiveZeros.CoupledRankPhysicalWitness
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets PaperRegularNoReturn SevenColumnProjection

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def halfWord : List Nat :=
  [12,1,16,0,0,1,6,1,0,0,0,0,1,6,1,0] ++ List.replicate 14 0

def pairedWord : List Nat := halfWord ++ halfWord.reverse

def columns : Nat → Nat := digitAt pairedWord

def afterColumns : Nat → Nat := nextColumns columns 60

theorem word_length : pairedWord.length=60 := by
  decide +kernel

private theorem bounded_symmetric_table : ∀ i : Fin 60,
    columns i.val≤18 ∧ columns i.val=columns (60-1-i.val) := by
  decide +kernel

theorem source_admissible : Admissible 60 columns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (bounded_symmetric_table ⟨i,hi⟩).1
  · intro i hi
    exact (bounded_symmetric_table ⟨i,hi⟩).2
  · intro i hi hmid
    omega

/-- Every external bit in the coupled transition is from this same word. -/
theorem actual_carries :
    carry columns 60=1 ∧ carry columns 58=1 ∧
      carry columns 4=0 ∧ carry columns 44=0 := by
  decide +kernel

theorem source_windows :
    wordPrefix columns 3=[12,1,16] ∧
      (columns 7,columns 6,columns 5,columns 4)=(1,6,1,0) ∧
      (columns 12,columns 13,columns 14,columns 15)=(1,6,1,0) := by
  decide +kernel

theorem source_band : Band columns 8 12 0 := by
  intro i hlo hhi
  have hi : i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases hi with hi | hi | hi | hi <;> subst i <;> decide +kernel

/-- Membership is reused from the saved width-three certificate. -/
theorem source_outer_mask :
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix columns 3) := by
  have hc : SevenColumn.Certificate.wordCode (wordPrefix columns 3)=11226 := by
    decide +kernel
  unfold Agent124.Forward.Mem
  rw [hc]
  exact OuterTwelveAllowed.initial_and_allowed_membership.2

theorem actual_gap : gapStep columns 60 (8,12)=(9,12) := by
  simp [gapStep,actual_carries.1]

theorem actual_next_width : nextWidth columns 60=61 := by
  decide +kernel

private theorem finite_updates :
    outerTwoNext 12 1 1=(3,4) ∧
      FrontFourCycle.frontFourStep 1 1 6 1 0 0=(1,7,7,1) := by
  decide +kernel

theorem actual_outer_transition :
    (afterColumns 0,afterColumns 1)=(3,4) := by
  have ho := (outer_two_actual_transition columns 60
    source_admissible (by decide)).1
  rw [actual_carries.2.1] at ho
  change outerTwoNext 12 1 1=(afterColumns 0,afterColumns 1) at ho
  exact ho.symm.trans finite_updates.1

/-- Both full windows follow the established actual zero-front identities. -/
theorem actual_front_transitions :
    (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=(1,7,7,1) ∧
      (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=(1,7,7,1) := by
  have hl := left_front_four_transition columns 60 8 12
    source_admissible (by decide) (by decide) (by decide) source_band
  rw [actual_gap,actual_carries.1,actual_carries.2.2.1] at hl
  change (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=
    FrontFourCycle.frontFourStep 1 1 6 1 0 0 at hl
  have hr := right_front_four_transition columns 60 8 12
    source_admissible (by decide) (by decide) (by decide) source_band
  rw [actual_gap,actual_carries.1,actual_carries.2.2.2] at hr
  change (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=
    FrontFourCycle.frontFourStep 1 1 6 1 0 0 at hr
  exact ⟨hl.trans finite_updates.2,hr.trans finite_updates.2⟩

theorem actual_next_band : Band afterColumns 9 12 0 := by
  have hz := zero_gap_step columns 60 (8,12) source_admissible (by decide) source_band
  rw [actual_gap] at hz
  exact hz

theorem source_not_palindrome (n : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d 60)
    (hrep : ∀ i, i<60 → columnSum d 60 i=columns i) :
    ¬Lychrel196.Palindrome n := by
  intro hp
  have hs := (palindrome_value_iff d 60 hc.2.1
    (Or.inr hc.2.2.1)).mp (by rw [hc.2.2.2]; exact hp)
  have he := hrep 1 (by decide)
  change columnSum d 60 1=1 at he
  have hs1 := hs 1 (by decide)
  simp only [columnSum,reflected] at he
  omega

/-- A positive nonpalindromic ordinary integer realizes the entire source,
not just independently chosen exterior or frontier coordinates. -/
theorem source_realized :
    ∃ n d, 0<n ∧ DecimalDigits.Canonical n d 60 ∧
      (∀ i, i<60 → columnSum d 60 i=columns i) ∧
      ¬Lychrel196.Palindrome n ∧
      Lychrel196.step n=DecimalDigits.value columns 60 := by
  have ha := source_admissible
  obtain ⟨n,d,hn,hc,hrep⟩ := valid_word_realizable columns 60
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  exact ⟨n,d,hn,hc,hrep,source_not_palindrome n d hc hrep,
    step_eq_word_value n d columns 60 hc hrep⟩

/-- The successor columns in both displayed frontier equations belong to
the actual ordinary successor of the same canonical source integer. -/
theorem canonical_step_realized :
    ∃ n d d', 0<n ∧ DecimalDigits.Canonical n d 60 ∧
      (∀ i, i<60 → columnSum d 60 i=columns i) ∧
      ¬Lychrel196.Palindrome n ∧
      DecimalDigits.Canonical (Lychrel196.step n) d' 61 ∧
      (∀ i, i<61 → columnSum d' 61 i=afterColumns i) := by
  obtain ⟨n,d,hn,hc,hrep,hpal,_⟩ := source_realized
  obtain ⟨d',hc',hrep'⟩ := iterPairs_representation n d columns 60 1 hc hrep
  change DecimalDigits.Canonical (Lychrel196.step n) d'
    (nextWidth columns 60) at hc'
  change (∀ i, i<nextWidth columns 60 →
    columnSum d' (nextWidth columns 60) i=afterColumns i) at hrep'
  rw [actual_next_width] at hc' hrep'
  exact ⟨n,d,d',hn,hc,hrep,hpal,hc',hrep'⟩

#print axioms word_length
#print axioms source_admissible
#print axioms actual_carries
#print axioms source_windows
#print axioms source_band
#print axioms source_outer_mask
#print axioms actual_gap
#print axioms actual_next_width
#print axioms actual_outer_transition
#print axioms actual_front_transitions
#print axioms actual_next_band
#print axioms source_not_palindrome
#print axioms source_realized
#print axioms canonical_step_realized
end X07AdaptiveZeros.CoupledRankPhysicalWitness

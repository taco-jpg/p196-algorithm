import P196.X07AdaptiveZeros.CoupledRankPhysicalWitness

/-!
A complete two-step ordinary history for the fixed outer-12 critical
frontier pattern. The critical word differs from the earlier one-step
witness only at paired positions3 and56. Its displayed predecessor is
normalized in full, using the existing nextColumns operation.

Both length-three prefixes belong to the saved forward mask. Every
outer/front input in the critical step is a carry of its one complete
word. This is a fixed physical history, not regular-seed reachability.
-/
namespace X07AdaptiveZeros.CoupledRankTwoStepWitness
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets PaperRegularNoReturn SevenColumnProjection

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def predecessorHalf : List Nat :=
  [6,0,18,0,0,0,13,0,0,0,0,0,0,13,0,0] ++ List.replicate 14 0

def predecessorWord : List Nat := predecessorHalf ++ predecessorHalf.reverse

def predecessorColumns : Nat → Nat := digitAt predecessorWord

def criticalHalf : List Nat :=
  [12,1,16,1,0,1,6,1,0,0,0,0,1,6,1,0] ++ List.replicate 14 0

def criticalWord : List Nat := criticalHalf ++ criticalHalf.reverse

def criticalColumns : Nat → Nat := digitAt criticalWord

def afterColumns : Nat → Nat := nextColumns criticalColumns 60

theorem word_lengths :
    predecessorWord.length=60 ∧ criticalWord.length=60 := by
  decide +kernel

private theorem predecessor_table : ∀ i : Fin 60,
    predecessorColumns i.val≤18 ∧
      predecessorColumns i.val=predecessorColumns (60-1-i.val) ∧
      nextColumns predecessorColumns 60 i.val=criticalColumns i.val := by
  decide +kernel

private theorem critical_table : ∀ i : Fin 60,
    criticalColumns i.val≤18 ∧
      criticalColumns i.val=criticalColumns (60-1-i.val) := by
  decide +kernel

theorem predecessor_admissible : Admissible 60 predecessorColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (predecessor_table ⟨i,hi⟩).1
  · intro i hi
    exact (predecessor_table ⟨i,hi⟩).2.1
  · intro i hi hmid
    omega

theorem critical_admissible : Admissible 60 criticalColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (critical_table ⟨i,hi⟩).1
  · intro i hi
    exact (critical_table ⟨i,hi⟩).2
  · intro i hi hmid
    omega

/-- The entire critical paired word is the actual normalization of one
complete predecessor, including the central region and both endpoints. -/
theorem exact_predecessor :
    carry predecessorColumns 60=0 ∧
      nextWidth predecessorColumns 60=60 ∧
      ∀ i, i<60 →
        nextColumns predecessorColumns 60 i=criticalColumns i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  exact (predecessor_table ⟨i,hi⟩).2.2

/-- This single stored lookup is separate from any actual history claim. -/
theorem predecessor_outer_mask :
    Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix predecessorColumns 3) := by
  have hc : SevenColumn.Certificate.wordCode
      (wordPrefix predecessorColumns 3)=9043 := by
    decide +kernel
  unfold Agent124.Forward.Mem
  rw [hc]
  decide +kernel

/-- The unchanged critical prefix reuses the earlier membership theorem. -/
theorem critical_outer_mask :
    Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix criticalColumns 3) := by
  change Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,16]
  have hm := CoupledRankPhysicalWitness.source_outer_mask
  rw [CoupledRankPhysicalWitness.source_windows.1] at hm
  exact hm

/-- A displayed interior island records the precise limitation that a
further image-history restriction may test; no such exclusion is assumed. -/
theorem predecessor_isolated_thirteen :
    (predecessorColumns 4,predecessorColumns 5,predecessorColumns 6,
      predecessorColumns 7,predecessorColumns 8)=(0,0,13,0,0) := by
  decide +kernel

theorem critical_carries :
    carry criticalColumns 60=1 ∧ carry criticalColumns 58=1 ∧
      carry criticalColumns 4=0 ∧ carry criticalColumns 44=0 := by
  decide +kernel

theorem critical_windows :
    wordPrefix criticalColumns 4=[12,1,16,1] ∧
      (criticalColumns 7,criticalColumns 6,criticalColumns 5,
        criticalColumns 4)=(1,6,1,0) ∧
      (criticalColumns 12,criticalColumns 13,criticalColumns 14,
        criticalColumns 15)=(1,6,1,0) := by
  decide +kernel

theorem critical_band : Band criticalColumns 8 12 0 := by
  intro i hlo hhi
  have hi : i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases hi with hi | hi | hi | hi <;> subst i <;> decide +kernel

theorem critical_gap : gapStep criticalColumns 60 (8,12)=(9,12) := by
  simp [gapStep,critical_carries.1]

theorem critical_next_width : nextWidth criticalColumns 60=61 := by
  decide +kernel

private theorem finite_updates :
    outerTwoNext 12 1 1=(3,4) ∧
      FrontFourCycle.frontFourStep 1 1 6 1 0 0=(1,7,7,1) := by
  decide +kernel

theorem critical_outer_transition :
    (afterColumns 0,afterColumns 1)=(3,4) := by
  have ho := (outer_two_actual_transition criticalColumns 60
    critical_admissible (by decide)).1
  rw [critical_carries.2.1] at ho
  change outerTwoNext 12 1 1=(afterColumns 0,afterColumns 1) at ho
  exact ho.symm.trans finite_updates.1

theorem critical_front_transitions :
    (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=(1,7,7,1) ∧
      (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=(1,7,7,1) := by
  have hl := left_front_four_transition criticalColumns 60 8 12
    critical_admissible (by decide) (by decide) (by decide) critical_band
  rw [critical_gap,critical_carries.1,critical_carries.2.2.1] at hl
  change (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=
    FrontFourCycle.frontFourStep 1 1 6 1 0 0 at hl
  have hr := right_front_four_transition criticalColumns 60 8 12
    critical_admissible (by decide) (by decide) (by decide) critical_band
  rw [critical_gap,critical_carries.1,critical_carries.2.2.2] at hr
  change (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=
    FrontFourCycle.frontFourStep 1 1 6 1 0 0 at hr
  exact ⟨hl.trans finite_updates.2,hr.trans finite_updates.2⟩

theorem after_band : Band afterColumns 9 12 0 := by
  have hz := zero_gap_step criticalColumns 60 (8,12)
    critical_admissible (by decide) critical_band
  rw [critical_gap] at hz
  exact hz

private theorem canonical_odd_column_not_palindrome
    (n : Nat) (d : Nat → Nat) (L i : Nat)
    (hc : DecimalDigits.Canonical n d L) (hi : i<L)
    (hodd : columnSum d L i%2=1) :
    ¬Lychrel196.Palindrome n := by
  intro hp
  have hs := (palindrome_value_iff d L hc.2.1
    (Or.inr hc.2.2.1)).mp (by rw [hc.2.2.2]; exact hp)
  have hsym := hs i hi
  simp only [columnSum,reflected] at hodd
  omega

theorem predecessor_not_palindrome (n : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d 60)
    (hrep : ∀ i, i<60 → columnSum d 60 i=predecessorColumns i) :
    ¬Lychrel196.Palindrome n := by
  apply canonical_odd_column_not_palindrome n d 60 6 hc (by decide)
  rw [hrep 6 (by decide)]
  decide +kernel

theorem critical_not_palindrome (n : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d 60)
    (hrep : ∀ i, i<60 → columnSum d 60 i=criticalColumns i) :
    ¬Lychrel196.Palindrome n := by
  apply canonical_odd_column_not_palindrome n d 60 1 hc (by decide)
  rw [hrep 1 (by decide)]
  decide +kernel

/-- One positive ordinary integer has the full predecessor word, its
actual first successor has the critical word, and its actual second
successor has the two critical output windows. The first two integers
are nonpalindromic. Both transitions use canonical complete words. -/
theorem canonical_two_step_realized :
    ∃ n d0 d1 d2, 0<n ∧
      DecimalDigits.Canonical n d0 60 ∧
      (∀ i, i<60 → columnSum d0 60 i=predecessorColumns i) ∧
      ¬Lychrel196.Palindrome n ∧
      DecimalDigits.Canonical (Lychrel196.step n) d1 60 ∧
      (∀ i, i<60 → columnSum d1 60 i=criticalColumns i) ∧
      ¬Lychrel196.Palindrome (Lychrel196.step n) ∧
      DecimalDigits.Canonical (Lychrel196.step (Lychrel196.step n)) d2 61 ∧
      (∀ i, i<61 → columnSum d2 61 i=afterColumns i) := by
  have ha := predecessor_admissible
  obtain ⟨n,d0,hn,hcan0,hrep0⟩ := valid_word_realizable predecessorColumns 60
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨d1,hcan1,hrep1⟩ := representation_next n d0 predecessorColumns 60
    hcan0 hrep0
  rw [exact_predecessor.2.1] at hcan1 hrep1
  have hcritical : ∀ i, i<60 → columnSum d1 60 i=criticalColumns i := by
    intro i hi
    exact (hrep1 i hi).trans (exact_predecessor.2.2 i hi)
  obtain ⟨d2,hcan2,hrep2⟩ := representation_next (Lychrel196.step n) d1
    criticalColumns 60 hcan1 hcritical
  rw [critical_next_width] at hcan2 hrep2
  exact ⟨n,d0,d1,d2,hn,hcan0,hrep0,
    predecessor_not_palindrome n d0 hcan0 hrep0,hcan1,hcritical,
    critical_not_palindrome (Lychrel196.step n) d1 hcan1 hcritical,hcan2,hrep2⟩

#print axioms word_lengths
#print axioms predecessor_admissible
#print axioms critical_admissible
#print axioms exact_predecessor
#print axioms predecessor_outer_mask
#print axioms critical_outer_mask
#print axioms predecessor_isolated_thirteen
#print axioms critical_carries
#print axioms critical_windows
#print axioms critical_band
#print axioms critical_gap
#print axioms critical_next_width
#print axioms critical_outer_transition
#print axioms critical_front_transitions
#print axioms after_band
#print axioms predecessor_not_palindrome
#print axioms critical_not_palindrome
#print axioms canonical_two_step_realized
end X07AdaptiveZeros.CoupledRankTwoStepWitness

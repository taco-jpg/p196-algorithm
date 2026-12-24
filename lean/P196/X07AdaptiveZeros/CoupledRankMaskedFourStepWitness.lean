import P196.X07AdaptiveZeros.CoupledRankPhysicalWitness

/-!
One complete word realizes four ordinary additions, with widths
60,60,60,60,61. The critical fourth row has outer columns12,2 and both
frontier windows1,6,2,0; its successor has outer columns3,5 and both
windows1,7,8,2. Every carry belongs to the same complete row.

All four preceding prefixes pass the saved width-three mask. This uses
the allowed1,10,9 inverse branch and changes the earlier literal starting
row's fourth coefficient from10 to11. The canonical chain belongs to one
initial integer. No regular-seed or arbitrary backward-depth claim is made.
-/
namespace X07AdaptiveZeros.CoupledRankMaskedFourStepWitness
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets PaperRegularNoReturn SevenColumnProjection

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def earliestHalf : List Nat :=
  [1,10,9,5,2,5,3,0,0,0,0,0,0,3,5,2,5] ++ List.replicate 13 0

def earliestWord : List Nat := earliestHalf ++ earliestHalf.reverse

def earliestColumns : Nat → Nat := digitAt earliestWord

def initialHalf : List Nat :=
  [3,0,9,11,4,10,6,0,0,0,0,0,0,6,10,4,10] ++ List.replicate 13 0

def initialWord : List Nat := initialHalf ++ initialHalf.reverse

def initialColumns : Nat → Nat := digitAt initialWord

def middleHalf : List Nat :=
  [6,1,9,2,10,0,13,0,0,0,0,0,0,13,0,10,0,1] ++ List.replicate 12 0

def middleWord : List Nat := middleHalf ++ middleHalf.reverse

def middleColumns : Nat → Nat := digitAt middleWord

def criticalHalf : List Nat :=
  [12,2,18,5,0,2,6,1,0,0,0,0,1,6,2,0,1,2] ++ List.replicate 12 0

def criticalWord : List Nat := criticalHalf ++ criticalHalf.reverse

def criticalColumns : Nat → Nat := digitAt criticalWord

def afterColumns : Nat → Nat := nextColumns criticalColumns 60

theorem word_lengths :
    earliestWord.length=60 ∧ initialWord.length=60 ∧
      middleWord.length=60 ∧ criticalWord.length=60 := by
  decide +kernel

private theorem earliest_table : ∀ i : Fin 60,
    earliestColumns i.val≤18 ∧
      earliestColumns i.val=earliestColumns (60-1-i.val) ∧
      nextColumns earliestColumns 60 i.val=initialColumns i.val := by
  decide +kernel

private theorem initial_table : ∀ i : Fin 60,
    initialColumns i.val≤18 ∧
      initialColumns i.val=initialColumns (60-1-i.val) ∧
      nextColumns initialColumns 60 i.val=middleColumns i.val := by
  decide +kernel

private theorem middle_table : ∀ i : Fin 60,
    middleColumns i.val≤18 ∧
      middleColumns i.val=middleColumns (60-1-i.val) ∧
      nextColumns middleColumns 60 i.val=criticalColumns i.val := by
  decide +kernel

private theorem critical_table : ∀ i : Fin 60,
    criticalColumns i.val≤18 ∧
      criticalColumns i.val=criticalColumns (60-1-i.val) := by
  decide +kernel

theorem earliest_admissible : Admissible 60 earliestColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (earliest_table ⟨i,hi⟩).1
  · intro i hi
    exact (earliest_table ⟨i,hi⟩).2.1
  · intro i hi hmid
    omega

theorem initial_admissible : Admissible 60 initialColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (initial_table ⟨i,hi⟩).1
  · intro i hi
    exact (initial_table ⟨i,hi⟩).2.1
  · intro i hi hmid
    omega

theorem middle_admissible : Admissible 60 middleColumns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (middle_table ⟨i,hi⟩).1
  · intro i hi
    exact (middle_table ⟨i,hi⟩).2.1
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

/-- The new preceding step is checked on the entire paired row. -/
theorem preliminary_step :
    carry earliestColumns 60=0 ∧ nextWidth earliestColumns 60=60 ∧
      ∀ i, i<60 → nextColumns earliestColumns 60 i=initialColumns i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  exact (earliest_table ⟨i,hi⟩).2.2

/-- The entire first suffix image, including both endpoints and the centre. -/
theorem first_step :
    carry initialColumns 60=0 ∧ nextWidth initialColumns 60=60 ∧
      ∀ i, i<60 → nextColumns initialColumns 60 i=middleColumns i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  exact (initial_table ⟨i,hi⟩).2.2

/-- The critical source is the next complete actual suffix image. -/
theorem second_step :
    carry middleColumns 60=0 ∧ nextWidth middleColumns 60=60 ∧
      ∀ i, i<60 → nextColumns middleColumns 60 i=criticalColumns i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  exact (middle_table ⟨i,hi⟩).2.2

theorem row_prefixes :
    wordPrefix earliestColumns 3=[1,10,9] ∧
      wordPrefix initialColumns 3=[3,0,9] ∧
      wordPrefix middleColumns 3=[6,1,9] ∧
      wordPrefix criticalColumns 5=[12,2,18,5,0] ∧
      wordPrefix afterColumns 5=[3,5,11,14,5] := by
  decide +kernel

/-- Exactly four saved membership lookups; no reachability search. -/
theorem prefix_masks :
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix earliestColumns 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix initialColumns 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix middleColumns 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix criticalColumns 3) := by
  have hpre : SevenColumn.Certificate.wordCode (wordPrefix earliestColumns 3)=7419 := by
    decide +kernel
  have h0 : SevenColumn.Certificate.wordCode (wordPrefix initialColumns 3)=7951 := by
    decide +kernel
  have h1 : SevenColumn.Certificate.wordCode (wordPrefix middleColumns 3)=9053 := by
    decide +kernel
  have h2 : SevenColumn.Certificate.wordCode (wordPrefix criticalColumns 3)=11247 := by
    decide +kernel
  unfold Agent124.Forward.Mem
  rw [hpre,h0,h1,h2]
  decide +kernel

/-- The input bits for the critical outer map and both four-front maps
are carries of the same complete fourth row. -/
theorem critical_carries :
    carry criticalColumns 60=1 ∧ carry criticalColumns 58=1 ∧
      carry criticalColumns 4=0 ∧ carry criticalColumns 44=0 := by
  decide +kernel

theorem critical_windows :
    (criticalColumns 7,criticalColumns 6,criticalColumns 5,
      criticalColumns 4)=(1,6,2,0) ∧
      (criticalColumns 12,criticalColumns 13,criticalColumns 14,
        criticalColumns 15)=(1,6,2,0) := by
  decide +kernel

private theorem preliminary_gap :
    gapStep earliestColumns 60 (7,13)=(7,13) := by
  decide +kernel

private theorem suffix_gap_history :
    gapStep initialColumns 60 (7,13)=(7,13) ∧
      gapStep middleColumns 60 (7,13)=(8,12) ∧
      gapStep criticalColumns 60 (8,12)=(9,12) := by
  decide +kernel

/-- One tracked gap is retained through all four physical steps. -/
theorem gap_history :
    gapStep earliestColumns 60 (7,13)=(7,13) ∧
      gapStep initialColumns 60 (7,13)=(7,13) ∧
      gapStep middleColumns 60 (7,13)=(8,12) ∧
      gapStep criticalColumns 60 (8,12)=(9,12) :=
  ⟨preliminary_gap,suffix_gap_history⟩

theorem earliest_band : Band earliestColumns 7 13 0 := by
  intro i hlo hhi
  have hi : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi <;> subst i <;> decide +kernel

theorem initial_band : Band initialColumns 7 13 0 := by
  have hz := zero_gap_step earliestColumns 60 (7,13)
    earliest_admissible (by decide) earliest_band
  rw [preliminary_gap] at hz
  intro i hlo hhi
  have h := hz i hlo hhi
  rw [preliminary_step.2.2 i (by omega)] at h
  exact h

theorem middle_band : Band middleColumns 7 13 0 := by
  have hz := zero_gap_step initialColumns 60 (7,13)
    initial_admissible (by decide) initial_band
  rw [suffix_gap_history.1] at hz
  intro i hlo hhi
  have h := hz i hlo hhi
  rw [first_step.2.2 i (by omega)] at h
  exact h

theorem critical_band : Band criticalColumns 8 12 0 := by
  have hz := zero_gap_step middleColumns 60 (7,13)
    middle_admissible (by decide) middle_band
  rw [suffix_gap_history.2.1] at hz
  intro i hlo hhi
  have h := hz i hlo hhi
  rw [second_step.2.2 i (by omega)] at h
  exact h

theorem critical_gap : gapStep criticalColumns 60 (8,12)=(9,12) :=
  suffix_gap_history.2.2

theorem critical_next_width : nextWidth criticalColumns 60=61 := by
  decide +kernel

private theorem finite_updates :
    outerTwoNext 12 2 1=(3,5) ∧
      FrontFourCycle.frontFourStep 1 1 6 2 0 0=(1,7,8,2) := by
  decide +kernel

theorem critical_outer_transition :
    (afterColumns 0,afterColumns 1)=(3,5) := by
  have ho := (outer_two_actual_transition criticalColumns 60
    critical_admissible (by decide)).1
  rw [critical_carries.2.1] at ho
  change outerTwoNext 12 2 1=(afterColumns 0,afterColumns 1) at ho
  exact ho.symm.trans finite_updates.1

theorem critical_front_transitions :
    (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=(1,7,8,2) ∧
      (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=(1,7,8,2) := by
  have hl := left_front_four_transition criticalColumns 60 8 12
    critical_admissible (by decide) (by decide) (by decide) critical_band
  rw [critical_gap,critical_carries.1,critical_carries.2.2.1] at hl
  change (afterColumns 8,afterColumns 7,afterColumns 6,afterColumns 5)=
    FrontFourCycle.frontFourStep 1 1 6 2 0 0 at hl
  have hr := right_front_four_transition criticalColumns 60 8 12
    critical_admissible (by decide) (by decide) (by decide) critical_band
  rw [critical_gap,critical_carries.1,critical_carries.2.2.2] at hr
  change (afterColumns 12,afterColumns 13,afterColumns 14,afterColumns 15)=
    FrontFourCycle.frontFourStep 1 1 6 2 0 0 at hr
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

/-- All five canonical rows belong to one ordinary integer and its four
successive additions. The critical row has THREE actual prior images.
The first four integers are nonpalindromic; all four preceding paired
prefixes satisfy the saved mask by prefix_masks. -/
theorem canonical_four_step_realized :
    ∃ n d0 d1 d2 d3 d4, 0<n ∧
      DecimalDigits.Canonical n d0 60 ∧
      (∀ i, i<60 → columnSum d0 60 i=earliestColumns i) ∧
      ¬Lychrel196.Palindrome n ∧
      DecimalDigits.Canonical (Lychrel196.step n) d1 60 ∧
      (∀ i, i<60 → columnSum d1 60 i=initialColumns i) ∧
      ¬Lychrel196.Palindrome (Lychrel196.step n) ∧
      DecimalDigits.Canonical (Lychrel196.step (Lychrel196.step n)) d2 60 ∧
      (∀ i, i<60 → columnSum d2 60 i=middleColumns i) ∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) ∧
      DecimalDigits.Canonical
        (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) d3 60 ∧
      (∀ i, i<60 → columnSum d3 60 i=criticalColumns i) ∧
      ¬Lychrel196.Palindrome
        (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) ∧
      DecimalDigits.Canonical
        (Lychrel196.step (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))) d4 61 ∧
      (∀ i, i<61 → columnSum d4 61 i=afterColumns i) := by
  have ha := earliest_admissible
  obtain ⟨n,d0,hn,hcan0,hrep0⟩ := valid_word_realizable earliestColumns 60
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨d1,hcan1,hr1⟩ := representation_next n d0 earliestColumns 60
    hcan0 hrep0
  rw [preliminary_step.2.1] at hcan1 hr1
  have hrep1 : ∀ i, i<60 → columnSum d1 60 i=initialColumns i := by
    intro i hi
    exact (hr1 i hi).trans (preliminary_step.2.2 i hi)
  obtain ⟨d2,hcan2,hr2⟩ := representation_next (Lychrel196.step n)
    d1 initialColumns 60 hcan1 hrep1
  rw [first_step.2.1] at hcan2 hr2
  have hrep2 : ∀ i, i<60 → columnSum d2 60 i=middleColumns i := by
    intro i hi
    exact (hr2 i hi).trans (first_step.2.2 i hi)
  obtain ⟨d3,hcan3,hr3⟩ := representation_next
    (Lychrel196.step (Lychrel196.step n)) d2 middleColumns 60 hcan2 hrep2
  rw [second_step.2.1] at hcan3 hr3
  have hrep3 : ∀ i, i<60 → columnSum d3 60 i=criticalColumns i := by
    intro i hi
    exact (hr3 i hi).trans (second_step.2.2 i hi)
  obtain ⟨d4,hcan4,hrep4⟩ := representation_next
    (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))
    d3 criticalColumns 60 hcan3 hrep3
  rw [critical_next_width] at hcan4 hrep4
  have hnp0 : ¬Lychrel196.Palindrome n := by
    apply canonical_odd_column_not_palindrome n d0 60 0 hcan0 (by decide)
    rw [hrep0 0 (by decide)]
    decide +kernel
  have hnp1 : ¬Lychrel196.Palindrome (Lychrel196.step n) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step n) d1 60 0 hcan1 (by decide)
    rw [hrep1 0 (by decide)]
    decide +kernel
  have hnp2 : ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step (Lychrel196.step n)) d2 60 1 hcan2 (by decide)
    rw [hrep2 1 (by decide)]
    decide +kernel
  have hnp3 : ¬Lychrel196.Palindrome
      (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))
      d3 60 3 hcan3 (by decide)
    rw [hrep3 3 (by decide)]
    decide +kernel
  exact ⟨n,d0,d1,d2,d3,d4,hn,hcan0,hrep0,hnp0,hcan1,hrep1,hnp1,
    hcan2,hrep2,hnp2,hcan3,hrep3,hnp3,hcan4,hrep4⟩

#print axioms word_lengths
#print axioms earliest_admissible
#print axioms initial_admissible
#print axioms middle_admissible
#print axioms critical_admissible
#print axioms preliminary_step
#print axioms first_step
#print axioms second_step
#print axioms row_prefixes
#print axioms prefix_masks
#print axioms critical_carries
#print axioms critical_windows
#print axioms gap_history
#print axioms earliest_band
#print axioms initial_band
#print axioms middle_band
#print axioms critical_band
#print axioms critical_gap
#print axioms critical_next_width
#print axioms critical_outer_transition
#print axioms critical_front_transitions
#print axioms after_band
#print axioms canonical_four_step_realized
end X07AdaptiveZeros.CoupledRankMaskedFourStepWitness

import P196.X07AdaptiveZeros.JointWidthCycle
import P196.X07AdaptiveZeros.JointCycleRepeat

/-!
Reachability and arbitrary repetition of the width-sharp independent-input
cycle. The eighteen-edge entry has erosion twelve and six overflows.
Appending n existing sixteen-edge cycles gives erosion 12+10*n and growth
6+4*n. The parameters r=20+10*n and s=26+12*n saturate 6*r+10=5*s;
every proper prefix has positive symbolic reserve, and the last edge
exhausts it. No ordinary decimal realization is asserted.
-/

namespace X07AdaptiveZeros.JointWidthReachable
open X07AdaptiveZeros.JointCycle
open X07AdaptiveZeros.JointWidthCycle

def overflowCount : State → List Input → Nat
  | _, [] => 0
  | s, u :: us => overflow s u + overflowCount (step s u).1 us

/-- Every source state of the listed transitions satisfies Valid. -/
def validSources : State → List Input → Bool
  | _, [] => true
  | s, u :: us => decide (Valid s) && validSources (step s u).1 us

theorem overflowCount_append (s : State) (xs ys : List Input) :
    overflowCount s (xs ++ ys) =
      overflowCount s xs + overflowCount (run s xs).1 ys := by
  induction xs generalizing s with
  | nil => simp [overflowCount, run]
  | cons u us ih => simp [overflowCount, run, ih, Nat.add_assoc]

#print axioms overflowCount_append

theorem validSources_append (s : State) (xs ys : List Input) :
    validSources s (xs ++ ys) =
      (validSources s xs && validSources (run s xs).1 ys) := by
  induction xs generalizing s with
  | nil => simp [validSources, run]
  | cons u us ih => simp [validSources, run, ih, Bool.and_assoc]

#print axioms validSources_append

def widthState : State := stateAt 0

def phaseEntryInputs : List Input :=
  [⟨false, false, true⟩, zeroInput, ⟨false, true, false⟩,
   zeroInput, ⟨false, true, true⟩, zeroInput]

/-- Four-edge pieces keep finite normalization computations short. -/
def widthBlock (k : Nat) : List Input := (controls.drop (4*k)).take 4

def widthEntryInputs : List Input :=
  phaseEntryInputs ++ widthBlock 1 ++ widthBlock 2 ++ widthBlock 3

def widthLoopInputs : List Input := controls

def initialPrefix : List Input :=
  phaseEntryInputs ++ widthBlock 1 ++ widthBlock 2 ++ (widthBlock 3).take 3

def loopPrefix : List Input :=
  widthBlock 0 ++ widthBlock 1 ++ widthBlock 2 ++ (widthBlock 3).take 3

theorem phase_entry_certificate :
    phaseEntryInputs.length = 6 ∧
    run initial phaseEntryInputs = (stateAt 4, 3) ∧
    overflowCount initial phaseEntryInputs = 3 ∧
    validSources initial phaseEntryInputs = true := by
  decide

#print axioms phase_entry_certificate

private theorem block_certificate : ∀ k : Fin 4,
    (widthBlock k.val).length = 4 ∧
    run (stateAt (4*k.val)) (widthBlock k.val) =
      (stateAt (4*(k.val+1)), if k.val=0 then 1 else 3) ∧
    overflowCount (stateAt (4*k.val)) (widthBlock k.val) = 1 ∧
    validSources (stateAt (4*k.val)) (widthBlock k.val) = true := by
  decide

private theorem block_zero :
    (widthBlock 0).length = 4 ∧
    run (stateAt 0) (widthBlock 0) = (stateAt 4, 1) ∧
    overflowCount (stateAt 0) (widthBlock 0) = 1 ∧
    validSources (stateAt 0) (widthBlock 0) = true :=
  block_certificate ⟨0, by decide⟩

private theorem block_one :
    (widthBlock 1).length = 4 ∧
    run (stateAt 4) (widthBlock 1) = (stateAt 8, 3) ∧
    overflowCount (stateAt 4) (widthBlock 1) = 1 ∧
    validSources (stateAt 4) (widthBlock 1) = true :=
  block_certificate ⟨1, by decide⟩

private theorem block_two :
    (widthBlock 2).length = 4 ∧
    run (stateAt 8) (widthBlock 2) = (stateAt 12, 3) ∧
    overflowCount (stateAt 8) (widthBlock 2) = 1 ∧
    validSources (stateAt 8) (widthBlock 2) = true :=
  block_certificate ⟨2, by decide⟩

private theorem block_three :
    (widthBlock 3).length = 4 ∧
    run (stateAt 12) (widthBlock 3) = (stateAt 0, 3) ∧
    overflowCount (stateAt 12) (widthBlock 3) = 1 ∧
    validSources (stateAt 12) (widthBlock 3) = true := by
  have h := block_certificate ⟨3, by decide⟩
  have hwrap : stateAt 16=stateAt 0 := by decide
  change (widthBlock 3).length = 4 ∧
    run (stateAt 12) (widthBlock 3) = (stateAt 16, 3) ∧
    overflowCount (stateAt 12) (widthBlock 3) = 1 ∧
    validSources (stateAt 12) (widthBlock 3) = true at h
  rw [hwrap] at h
  exact h

private theorem last_block_prefix_certificate :
    run (stateAt 12) ((widthBlock 3).take 3) = (stateAt 15, 2) ∧
    overflowCount (stateAt 12) ((widthBlock 3).take 3) = 0 ∧
    validSources (stateAt 12) ((widthBlock 3).take 3) = true := by
  decide

private theorem loop_segments :
    widthLoopInputs = widthBlock 0 ++ widthBlock 1 ++ widthBlock 2 ++ widthBlock 3 := by
  decide

theorem initial_width_certificate :
    widthEntryInputs.length = 18 ∧
    run initial widthEntryInputs = (widthState, 12) ∧
    overflowCount initial widthEntryInputs = 6 ∧
    validSources initial widthEntryInputs = true := by
  have b1 := block_one
  have b2 := block_two
  have b3 := block_three
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simpa only [widthEntryInputs, widthState, run_append, phase_entry_certificate.2.1,
      b1.2.1, b2.2.1, b3.2.1]
  · simp only [widthEntryInputs, overflowCount_append, run_append, phase_entry_certificate.2.1,
      phase_entry_certificate.2.2.1, b1.2.1, b2.2.1, b3.2.1,
      b1.2.2.1, b2.2.2.1, b3.2.2.1]
  · simp only [widthEntryInputs, validSources_append, run_append, phase_entry_certificate.2.1,
      phase_entry_certificate.2.2.2, b1.2.1, b2.2.1, b3.2.1,
      b1.2.2.2, b2.2.2.2, b3.2.2.2, Bool.true_and]

#print axioms initial_width_certificate

theorem width_loop_certificate :
    widthLoopInputs.length = 16 ∧
    run widthState widthLoopInputs = (widthState, 10) ∧
    overflowCount widthState widthLoopInputs = 4 ∧
    validSources widthState widthLoopInputs = true ∧ Valid widthState := by
  have b0 := block_zero
  have b1 := block_one
  have b2 := block_two
  have b3 := block_three
  refine ⟨by decide, ?_, ?_, ?_, by decide⟩
  · simpa only [loop_segments, widthState, run_append, b0.2.1, b1.2.1,
      b2.2.1, b3.2.1]
  · simp only [loop_segments, widthState, overflowCount_append, run_append, b0.2.1,
      b1.2.1, b2.2.1, b3.2.1, b0.2.2.1, b1.2.2.1, b2.2.2.1, b3.2.2.1]
  · simp only [loop_segments, widthState, validSources_append, run_append, b0.2.1,
      b1.2.1, b2.2.1, b3.2.1, b0.2.2.2, b1.2.2.2, b2.2.2.2,
      b3.2.2.2, Bool.true_and]

#print axioms width_loop_certificate

theorem before_last_certificates :
    widthEntryInputs = initialPrefix ++ [zeroInput] ∧
    widthLoopInputs = loopPrefix ++ [zeroInput] ∧
    run initial initialPrefix = (stateAt 15, 11) ∧
    run widthState loopPrefix = (stateAt 15, 9) := by
  have b0 := block_zero
  have b1 := block_one
  have b2 := block_two
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [initialPrefix, run_append, phase_entry_certificate.2.1,
      b1.2.1, b2.2.1, last_block_prefix_certificate.1]
  · simp only [loopPrefix, widthState, run_append, b0.2.1,
      b1.2.1, b2.2.1, last_block_prefix_certificate.1]

#print axioms before_last_certificates

def widthRepeats : Nat → List Input
  | 0 => []
  | n + 1 => widthRepeats n ++ widthLoopInputs

theorem run_width_repeats (n : Nat) :
    run widthState (widthRepeats n) = (widthState, 10*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [widthRepeats, run_append, ih, width_loop_certificate.2.1, Nat.mul_succ]

#print axioms run_width_repeats

theorem width_repeats_overflows (n : Nat) :
    overflowCount widthState (widthRepeats n) = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [widthRepeats, overflowCount_append, run_width_repeats,
        width_loop_certificate.2.2.1, ih, Nat.mul_succ]

#print axioms width_repeats_overflows

theorem width_repeats_valid (n : Nat) :
    validSources widthState (widthRepeats n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [widthRepeats, validSources_append, run_width_repeats,
        width_loop_certificate.2.2.2.1, ih]

#print axioms width_repeats_valid

theorem width_repeats_length (n : Nat) :
    (widthRepeats n).length = 16*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [widthRepeats, width_loop_certificate.1, ih, Nat.mul_succ]

#print axioms width_repeats_length

theorem initial_width_repeat_trace (n : Nat) :
    (widthEntryInputs ++ widthRepeats n).length = 18+16*n ∧
    run initial (widthEntryInputs ++ widthRepeats n) = (widthState, 12+10*n) ∧
    overflowCount initial (widthEntryInputs ++ widthRepeats n) = 6+4*n ∧
    validSources initial (widthEntryInputs ++ widthRepeats n) = true ∧
    Valid (run initial (widthEntryInputs ++ widthRepeats n)).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [initial_width_certificate.1, width_repeats_length]
  · simp [run_append, initial_width_certificate.2.1, run_width_repeats]
  · simp [overflowCount_append, initial_width_certificate.2.1,
      initial_width_certificate.2.2.1, width_repeats_overflows]
  · simp [validSources_append, initial_width_certificate.2.1,
      initial_width_certificate.2.2.2, width_repeats_valid]
  · simpa only [run_append, initial_width_certificate.2.1,
      run_width_repeats] using width_loop_certificate.2.2.2.2

#print axioms initial_width_repeat_trace

def beforeLast : Nat → List Input
  | 0 => initialPrefix
  | n+1 => (widthEntryInputs ++ widthRepeats n) ++ loopPrefix

theorem before_last_trace (n : Nat) :
    widthEntryInputs ++ widthRepeats n = beforeLast n ++ [zeroInput] ∧
    run initial (beforeLast n) = (stateAt 15, 11+10*n) := by
  cases n with
  | zero => simpa [beforeLast, widthRepeats] using
      And.intro before_last_certificates.1 before_last_certificates.2.2.1
  | succ n =>
      constructor
      · simp only [widthRepeats, beforeLast, before_last_certificates.2.1,
          List.append_assoc]
      · simp [beforeLast, run_append, initial_width_certificate.2.1,
          run_width_repeats, before_last_certificates.2.2.2, Nat.mul_succ,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

#print axioms before_last_trace

/-- Every proper prefix retains at least one symbolic zero cell at the
saturating parameter. The final transition consumes the last cell. -/

theorem saturated_proper_prefix_positive (n t : Nat)
    (ht : t < (widthEntryInputs ++ widthRepeats n).length) :
    0 < ((20+10*n)-8) -
      (run initial ((widthEntryInputs ++ widthRepeats n).take t)).2 := by
  have hb := before_last_trace n
  have hlen : t ≤ (beforeLast n).length := by
    rw [hb.1, List.length_append] at ht
    simp only [List.length_cons, List.length_nil] at ht
    omega
  have htaken : (widthEntryInputs ++ widthRepeats n).take t =
      (beforeLast n).take t := by
    rw [hb.1]
    exact List.take_append_of_le_length hlen
  have hmono := prefix_cost_le initial ((beforeLast n).take t)
    ((beforeLast n).drop t)
  rw [List.take_append_drop, hb.2] at hmono
  rw [htaken]
  dsimp only at hmono
  omega

#print axioms saturated_proper_prefix_positive

/-- Infinitely many symbolic parameter pairs attain the +10 constant.
Only erosion and width accounting are asserted, not a decimal return. -/

theorem saturated_parameter_family (n : Nat) :
    (run initial (widthEntryInputs ++ widthRepeats n)).2 = (20+10*n)-8 ∧
    2*(26+12*n)+4 = 2*(20+10*n)+10+
      overflowCount initial (widthEntryInputs ++ widthRepeats n) ∧
    6*(20+10*n)+10 = 5*(26+12*n) := by
  have hr := (initial_width_repeat_trace n).2.1
  have hg := (initial_width_repeat_trace n).2.2.1
  rw [hr, hg]
  dsimp only
  omega

#print axioms saturated_parameter_family

/-- With two additional cells, every prefix also satisfies the older
span-at-least-two guard for arbitrary prescribed repetition counts. -/

theorem phase16_width_prefix_reserve (n r : Nat)
    (headInputs tailInputs : List Input)
    (hpath : widthEntryInputs ++ widthRepeats n = headInputs ++ tailInputs)
    (hr : 10*n+22 ≤ r) :
    2 ≤ (r-8) - (run initial headInputs).2 := by
  have hmono := prefix_cost_le initial headInputs tailInputs
  have htotal : (run initial (headInputs ++ tailInputs)).2 = 12+10*n := by
    rw [← hpath, (initial_width_repeat_trace n).2.1]
  rw [htotal] at hmono
  omega

#print axioms phase16_width_prefix_reserve

end X07AdaptiveZeros.JointWidthReachable

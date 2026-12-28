import P196.FoldedDFAMonitor.NativeRefinements.RollingPairFocusedCandidate0001
import P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory32_0001
import P196.FoldedDFAMonitor.NativeRefinements.Rolling32TupleSlots0001

/-! New numeric rolling32 coordinate. Its projection retains the complete
previous rolling16 state. Terminal slots are exact component pairs, never
packed JavaScript Numbers. The inherited Nat-to-typed-DFA gap is unchanged. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPair32FocusedCandidate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := LengthThreeFocusedPrefixCandidate0001.states * 32
def project (q : Nat) : Nat := q / 32
def tag (q : Nat) : Fin 32 := ⟨q % 32, Nat.mod_lt _ (by decide)⟩

def step (q symbol : Nat) : Nat :=
  32 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
    (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).val

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, symbol :: rest => run (step q symbol) rest

def projectToOld (q : Nat) : Nat :=
  16 * project q + (RollingPairResidueMemory32_0001.projectTag (tag q)).val

theorem project_step (q symbol : Nat) :
    project (step q symbol) =
      LengthThreeFocusedPrefixCandidate0001.step (project q) symbol := by
  have h := (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).isLt
  change (32 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
    (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).val) / 32 = _
  omega

theorem tag_step (q symbol : Nat) :
    tag (step q symbol) =
      RollingPairResidueMemory32_0001.advanceTag (tag q) symbol := by
  apply Fin.ext
  have h := (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).isLt
  change (32 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
    (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).val) % 32 = _
  omega

theorem old_project_projectToOld (q : Nat) :
    RollingPairFocusedCandidate0001.project (projectToOld q) = project q := by
  have h := (RollingPairResidueMemory32_0001.projectTag (tag q)).isLt
  change (16 * project q +
    (RollingPairResidueMemory32_0001.projectTag (tag q)).val) / 16 = _
  omega

theorem old_tag_projectToOld (q : Nat) :
    RollingPairFocusedCandidate0001.tag (projectToOld q) =
      (RollingPairResidueMemory32_0001.projectTag (tag q)).val := by
  have h := (RollingPairResidueMemory32_0001.projectTag (tag q)).isLt
  change (16 * project q +
    (RollingPairResidueMemory32_0001.projectTag (tag q)).val) % 16 = _
  omega

theorem projectToOld_step (q symbol : Nat) :
    projectToOld (step q symbol) =
      RollingPairFocusedCandidate0001.step (projectToOld q) symbol := by
  have h := congrArg Fin.val
    (RollingPairResidueMemory32_0001.register_step_projection (tag q) symbol)
  change (RollingPairResidueMemory32_0001.projectTag
    (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol)).val =
      RollingPairResidueMemory0001.advanceTag
        (RollingPairResidueMemory32_0001.projectTag (tag q)).val symbol at h
  calc
    projectToOld (step q symbol) =
        16 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
          (RollingPairResidueMemory32_0001.projectTag
            (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol)).val := by
      rw [projectToOld, project_step, tag_step]
    _ = 16 * LengthThreeFocusedPrefixCandidate0001.step (project q) symbol +
          RollingPairResidueMemory0001.advanceTag
            (RollingPairResidueMemory32_0001.projectTag (tag q)).val symbol := by
      rw [h]
    _ = RollingPairFocusedCandidate0001.step (projectToOld q) symbol := by
      simp only [RollingPairFocusedCandidate0001.step,
        old_project_projectToOld, old_tag_projectToOld]

theorem run_projection (q : Nat) (xs : List Nat) :
    projectToOld (run q xs) =
      RollingPairFocusedCandidate0001.run (projectToOld q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons symbol xs ih =>
      simpa only [run, RollingPairFocusedCandidate0001.run, projectToOld_step]
        using ih (step q symbol)

theorem run_erasure (q : Nat) (xs : List Nat) :
    project (run q xs) =
      LengthThreeFocusedPrefixCandidate0001.run (project q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons symbol xs ih =>
      simpa only [run, LengthThreeFocusedPrefixCandidate0001.run, project_step]
        using ih (step q symbol)

theorem exact_capacity : states = 1158929494060800 := by decide +kernel

theorem step_bound (q symbol : Nat)
    (hbase : LengthThreeFocusedPrefixCandidate0001.step (project q) symbol <
      LengthThreeFocusedPrefixCandidate0001.states) : step q symbol < states := by
  have h := (RollingPairResidueMemory32_0001.advanceTag (tag q) symbol).isLt
  unfold step states
  omega

theorem tuple_component_bounds (q : Nat) (k : Fin 11) (hq : q < states) :
    q < 9007199254740992 ∧ k.val < 9007199254740992 := by
  have hc := exact_capacity
  have hk := k.isLt
  omega

theorem packed_slot_capacity_exceeds_number_limit :
    9007199254740992 < states * 11 := by
  have h := Rolling32TupleSlots0001.states_exact_but_packed_slots_too_large
  have hc := exact_capacity
  unfold Rolling32TupleSlots0001.stateCapacity
    Rolling32TupleSlots0001.numberStrictLimit at h
  omega

#print axioms run_projection
#print axioms run_erasure
#print axioms exact_capacity
#print axioms tuple_component_bounds
#print axioms packed_slot_capacity_exceeds_number_limit
end Agent104.DFASafety.NativeRefinements.RollingPair32FocusedCandidate0001

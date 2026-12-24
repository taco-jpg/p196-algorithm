import P196.FixedTraceK4Cut.Check00
import P196.FixedTraceK4Cut.Check01
import P196.FixedTraceK4Cut.Check02
import P196.FixedTraceK4Cut.Check03
import P196.FixedTraceK4Cut.Check04
import P196.FixedTraceK4Cut.Check05
import P196.FixedTraceK4Cut.Check06
import P196.FixedTraceK4Cut.Check07
import P196.UniformCapPrefixGraph.RelaxedWitness

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem every_stage (i : Fin 8) : stageB parameters masks i.val=true := by
  have hi := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨
      i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · simpa only [h] using checked_00
  · simpa only [h] using checked_01
  · simpa only [h] using checked_02
  · simpa only [h] using checked_03
  · simpa only [h] using checked_04
  · simpa only [h] using checked_05
  · simpa only [h] using checked_06
  · simpa only [h] using checked_07

def sourceIndex (i : Fin 8) : Fin 9 := ⟨i.val,by omega⟩
def targetIndex (i : Fin 8) : Fin 9 := ⟨i.val+1,by omega⟩

def EightPath (state : Fin 9 → Fin 361)
    (extra : (i : Fin 8) → Fin (parameters i.val).portCount)
    (carry : Fin 8 → Fin 2) : Prop :=
  ∀ i : Fin 8, Step (parameters i.val)
    ((state (sourceIndex i)).val%19) ((state (sourceIndex i)).val/19)
    (extra i) (carry i)
    ((state (targetIndex i)).val%19) ((state (targetIndex i)).val/19)

/-- No choice of either hidden column or any omitted-suffix port realizes
these eight exact edges. The physical soundness bridge is separate. -/
theorem eight_edge_obstruction (state : Fin 9 → Fin 361)
    (extra : (i : Fin 8) → Fin (parameters i.val).portCount)
    (carry : Fin 8 → Fin 2) (h : EightPath state extra carry) : False := by
  have hd : ∀ n (hn : n<9), domainB masks n (state ⟨n,hn⟩)=true := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact initial_domain (state ⟨0,hn⟩)
    | succ n ih =>
        intro hn
        have hn8 : n<8 := by omega
        let i : Fin 8 := ⟨n,hn8⟩
        have hp := ih (by omega)
        have hs := stageB_sound parameters masks n (every_stage i)
          (state (sourceIndex i)) (state (targetIndex i)) (extra i) (carry i)
          hp (h i)
        exact hs
  have last := hd 8 (by decide)
  rw [final_domain] at last
  cases last

/-- The checked clocks are the original220..227 frames at scalar rotation0. -/
theorem original_clock_binding : ∀ i : Fin 8,
    (parameters i.val).high=N76UniformCapPrefixGraph.Six.high (originalPhase i.val) ∧
    (parameters i.val).moving=N76UniformCapPrefixGraph.Six.moving (originalPhase i.val) ∧
    (parameters i.val).value=N76UniformCapPrefixGraph.Six.value ⟨0,by decide⟩ (originalPhase i.val) := by
  decide +kernel

/-- Every specified pair comes from the already verified original K2
witness. The ninth row is its genuine phase0, following phase227. -/
theorem original_pair_binding : ∀ i : Fin 9,
    (parameters i.val).a=(N76UniformCapPrefixGraph.Six.RelaxedWitness.A (originalPhase i.val)).val ∧
    (parameters i.val).b=(N76UniformCapPrefixGraph.Six.RelaxedWitness.B (originalPhase i.val)).val := by
  decide +kernel

theorem target_pair_binding : ∀ i : Fin 8,
    (parameters i.val).y=(parameters (i.val+1)).a ∧
    (parameters i.val).z=(parameters (i.val+1)).b := by
  decide +kernel

theorem original_phase_successor : ∀ i : Fin 8,
    originalPhase (i.val+1)=N76UniformCapPrefixGraph.cycNext 228 (by decide) (originalPhase i.val) := by
  decide +kernel

theorem closing_phase_binding : (originalPhase 7).val=227 ∧ (originalPhase 8).val=0 := by
  decide +kernel

#print axioms every_stage
#print axioms eight_edge_obstruction
#print axioms original_clock_binding
#print axioms original_pair_binding
#print axioms target_pair_binding
#print axioms original_phase_successor
#print axioms closing_phase_binding
end N76FixedTraceK4Cut

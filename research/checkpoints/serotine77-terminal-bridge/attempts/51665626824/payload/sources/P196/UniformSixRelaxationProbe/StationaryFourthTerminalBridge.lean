import P196.UniformSixRelaxationProbe.StationaryTripleTailBridge
import P196.UniformSixRelaxationProbe.StationaryFourthStream

/-! A finite terminal correction for the exact projected fourth stream.
All fourth values, inlets, visible quotients and odd guards are retained.
A checked source at time t+1 supplies the target validity of the original
triple Step at time t. At the final projected time this source check is
absent, so either one further projected edge or explicit terminal validity
is used. No optimality assertion about the resulting margin is made. -/
namespace UniformSixRelaxationProbe.StationaryFourthTerminalBridge

open StationaryTripleCycle StationaryTripleTailBridge
open StationaryFourthProjection StationaryFourthStream

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rowOf (w z x v k : Nat → Nat) (t : Nat) : Row :=
  ⟨w t,z t,x t,v t,k t⟩

/-- The exact body of ProjectedFourthUpTo on the existing reference clock,
with its original witness streams named rather than reselected. -/
def ReferenceFourthWitness (T : Nat) (w z x b v k : Nat → Nat) : Prop :=
  (∀ t, t≤T → v t≤18 ∧ k t≤1 ∧ b t=(v t+k t)/10) ∧
  (∀ t, t<T →
    FourthProjected (decide (t%2=0))
      (uniform t) (v t) (w t) (z t) (x t) (k t)
      (v (t+1)) (w (t+1)) (z (t+1)) (x (t+1))) ∧
  (∀ t, t+2≤T → t%2=1 →
    (10≤v t → v t≤14 → v (t+1)=2*(v t-10) →
      2*(v t-10)+1≤v (t+2)) ∧
    (4≤v t → v t≤8 → v (t+1)=2*v t+2 →
      v (t+2)≤2*v t+1))

theorem projected_iff_same_witnesses
    (T : Nat) (w z x b : Nat → Nat) :
    ProjectedFourthUpTo T uniform w z x b ↔
      ∃ v k : Nat → Nat, ReferenceFourthWitness T w z x b v k :=
  Iff.rfl

/-- Every checked projected source is valid, using its supplied port. -/
theorem witness_source_valid
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (s : Nat) (hs : s<T) :
    Valid (phase s) (rowOf w z x v k s) := by
  exact (reference_valid_and_updates_of_three_tail_step s
    (rowOf w z x v k s) (rowOf w z x v k (s+1))
    (h.2.1 s hs).1).1

/-- The only additional input needed at an individual edge is validity of
its actual target Row, including the same target fourth value and inlet. -/
theorem witness_step_of_target_valid
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (s : Nat) (hs : s<T)
    (htarget : Valid (phase (s+1)) (rowOf w z x v k (s+1))) :
    Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) := by
  exact reference_step_of_three_tail_step s
    (rowOf w z x v k s) (rowOf w z x v k (s+1))
    (h.2.1 s hs).1 htarget

/-- An N-edge original Step path follows from at least N+1 projected
edges. The entire original T-horizon witness remains unchanged. -/
theorem witness_steps_on_prefix
    (T N : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (horizon : N+1≤T) :
    ∀ s, s<N →
      Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) := by
  intro s hs
  apply witness_step_of_target_valid T w z x b v k h s (by omega)
  exact witness_source_valid T w z x b v k h (s+1) (by omega)

/-- Explicit terminal validity permits the full T-edge original path. -/
theorem witness_steps_with_terminal_valid
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (hterminal : Valid (phase T) (rowOf w z x v k T)) :
    ∀ s, s<T →
      Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) := by
  intro s hs
  apply witness_step_of_target_valid T w z x b v k h s hs
  by_cases hnext : s+1<T
  · exact witness_source_valid T w z x b v k h (s+1) hnext
  · have heq : s+1=T := by omega
    simpa only [heq] using hterminal

/-- Existential transport retains one identical pair of witness functions,
all original terminal port bounds, all quotients and all odd guards. -/
theorem projected_prefix_same_witnesses
    (T N : Nat) (w z x b : Nat → Nat)
    (h : ProjectedFourthUpTo T uniform w z x b)
    (horizon : N+1≤T) :
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T w z x b v k ∧
      ∀ s, s<N →
        Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) := by
  obtain ⟨v,k,hvk⟩ := (projected_iff_same_witnesses T w z x b).mp h
  exact ⟨v,k,hvk,witness_steps_on_prefix T N w z x b v k hvk horizon⟩

def diagnosticSource : Row := ⟨0,8,2,0,0⟩
def diagnosticTarget : Row := ⟨0,8,10,0,0⟩

/-- A fixed exact endpoint example: the projected fourth edge and its
source validity hold, but the actual target fails the next Valid equation.
This is no claim about physical realizability or optimal rank margins. -/
theorem projected_terminal_counterexample :
    FourthProjected true 2 0 0 8 2 0 0 0 8 10 ∧
    Valid (phase 0) diagnosticSource ∧
    ¬ Valid (phase 1) diagnosticTarget ∧
    ¬ Step (phase 0) diagnosticSource diagnosticTarget := by
  decide +kernel

/-- No terminal fourth value or inlet repairs this retained triple.
Validity itself supplies the bounds needed for the quotient argument. -/
theorem diagnostic_no_valid_terminal_port (v k : Nat) :
    ¬ Valid (phase 1) (⟨0,8,10,v,k⟩ : Row) := by
  intro h
  have hv : v≤18 := h.2.2.2.1
  have hk : k≤1 := h.2.2.2.2.1
  have hlowW : (v+k)/10≤1 := by omega
  have hlowZ : (0+(v+k)/10)/10=0 := by omega
  have hlowX : (8+(0+(v+k)/10)/10)/10=0 := by omega
  have hboundary := h.2.2.2.2.2
  change (4+(10+(8+(0+(v+k)/10)/10)/10)/10)%10+4=8 at hboundary
  rw [hlowX] at hboundary
  omega

def diagnosticW : Nat → Nat := fun _ => 0
def diagnosticZ : Nat → Nat := fun _ => 8
def diagnosticX (t : Nat) : Nat := if t=0 then 2 else 10
def diagnosticB : Nat → Nat := fun _ => 0
def diagnosticV : Nat → Nat := fun _ => 0
def diagnosticK : Nat → Nat := fun _ => 0

/-- The same example satisfies the complete one-edge projected witness
contract, including both terminal port bounds and the original odd guards. -/
theorem diagnostic_full_witness :
    ReferenceFourthWitness 1 diagnosticW diagnosticZ diagnosticX
      diagnosticB diagnosticV diagnosticK := by
  refine ⟨?_,?_,?_⟩
  · intro t _ht
    change 0≤18 ∧ 0≤1 ∧ 0=(0+0)/10
    decide
  · intro t ht
    have heq : t=0 := by omega
    subst t
    change FourthProjected true 2 0 0 8 2 0 0 0 8 10
    exact projected_terminal_counterexample.1
  · intro t ht
    omega

/-- ProjectedFourthUpTo itself can end with an invalid original triple
target; the missing terminal premise is an actual specification gap. -/
theorem one_edge_projected_has_invalid_terminal :
    ProjectedFourthUpTo 1 uniform diagnosticW diagnosticZ diagnosticX diagnosticB ∧
    ∀ v k : Nat, ¬ Valid (phase 1) (⟨0,8,10,v,k⟩ : Row) := by
  constructor
  · exact (projected_iff_same_witnesses 1
      diagnosticW diagnosticZ diagnosticX diagnosticB).mpr
      ⟨diagnosticV,diagnosticK,diagnostic_full_witness⟩
  · exact diagnostic_no_valid_terminal_port

#print axioms projected_iff_same_witnesses
#print axioms witness_source_valid
#print axioms witness_step_of_target_valid
#print axioms witness_steps_on_prefix
#print axioms witness_steps_with_terminal_valid
#print axioms projected_prefix_same_witnesses
#print axioms projected_terminal_counterexample
#print axioms diagnostic_no_valid_terminal_port
#print axioms diagnostic_full_witness
#print axioms one_edge_projected_has_invalid_terminal
end UniformSixRelaxationProbe.StationaryFourthTerminalBridge

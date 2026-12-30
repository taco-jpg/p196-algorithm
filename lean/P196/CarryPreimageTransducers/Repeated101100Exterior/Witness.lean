import P196.CarryPreimageTransducers.Repeated101100Exterior.WitnessData

/-! The checked base-four path is repeated and rotated symbolically, giving
an actual rooted spatial self-loop for every positive temporal multiplier. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100
open PaperAdjacentOnes (Walk ReachableCycle)

def witnessState (k phase i : Nat) : PositionState (6*k) :=
  fun t => witnessPort i ((phase+t.val)%6)

theorem phase_index_surjective (phase r : Nat) (hr : r < 6) :
    ∃ t, t < 6 ∧ (phase+t)%6=r := by
  refine ⟨(r+6-phase%6)%6,Nat.mod_lt _ (by decide),?_⟩
  omega

theorem witness_root_state (k phase : Nat) :
    witnessState k phase 0=canonicalState (6*k) (clock phase) := by
  funext t
  exact witness_root_certificate ⟨(phase+t.val)%6,Nat.mod_lt _ (by decide)⟩

theorem witness_loop_state (k phase : Nat) : witnessState k phase 10=witnessState k phase 9 := by
  funext t
  exact witness_loop_certificate ⟨(phase+t.val)%6,Nat.mod_lt _ (by decide)⟩

def witnessColumn (k phase : Nat) (hk : 0 < k) (i : Fin 10) :
    PositionColumn 4 (6*k) (clock phase) (witnessState k phase i.val)
      (witnessState k phase (i.val+1)) where
  coefficient := fun t => witnessCoefficient i.val ((phase+t)%6)
  carry := fun t => witnessCarry i.val ((phase+t)%6)
  bounded := by
    intro t _
    exact witness_bound_certificate i ⟨(phase+t)%6,Nat.mod_lt _ (by decide)⟩
  closed := by
    have he : (phase+6*k)%6=(phase+0)%6 := by omega
    rw [he]
  steps := by
    intro t ht
    have h := witness_step_certificate i ⟨(phase+t)%6,Nat.mod_lt _ (by decide)⟩
    have he : ((phase+t)%6+1)%6=(phase+(t+1))%6 := by omega
    simpa only [witnessState,clock,he] using h
  source_valid := by
    intro t
    exact witness_valid_certificate ⟨i.val,by have := i.isLt; omega⟩
      ⟨(phase+t.val)%6,Nat.mod_lt _ (by decide)⟩
  target_valid := by
    intro t
    exact witness_valid_certificate ⟨i.val+1,by have := i.isLt; omega⟩
      ⟨(phase+t.val)%6,Nat.mod_lt _ (by decide)⟩
  positive_root := by
    intro he
    by_cases hi : i.val=0
    · rw [hi]
      exact witness_positive_certificate ⟨(phase+0)%6,Nat.mod_lt _ (by decide)⟩
    · obtain ⟨r,hr⟩ := witness_nonroot_certificate i (by omega)
      obtain ⟨t,ht,heidx⟩ := phase_index_surjective phase r.val r.isLt
      have htp : t < 6*k := by omega
      have hlow := congrArg (fun s : PositionState (6*k) => (s ⟨t,htp⟩).low) he
      change (witnessPort i.val ((phase+t)%6)).low=0 at hlow
      rw [heidx,hr] at hlow
      contradiction

theorem witness_edges (k phase : Nat) (hk : 0 < k) (i : Nat) (hi : i < 10) :
    PositionEdge 4 (6*k) (clock phase) (witnessState k phase i) (witnessState k phase (i+1)) :=
  ⟨witnessColumn k phase hk ⟨i,hi⟩⟩

theorem walk_of_edges {α : Type} {R : α → α → Prop} (v : Nat → α) (n : Nat)
    (h : ∀ i, i < n → R (v i) (v (i+1))) : Walk R n (v 0) (v n) := by
  induction n with
  | zero => exact Walk.nil _
  | succ n ih =>
    have hp := ih (by intro i hi; exact h i (by omega))
    exact hp.append (Walk.cons (h n (by omega)) (Walk.nil _))

/-- The actual reaching path and self-loop, with every edge satisfying the
source's positive canonical-root restriction at every time rotation. -/
theorem base_four_reaching_loop (k phase : Nat) (hk : 0 < k) :
    ∃ q : PositionState (6*k),
      Walk (PositionEdge 4 (6*k) (clock phase)) 9 (canonicalState (6*k) (clock phase)) q ∧
      PositionEdge 4 (6*k) (clock phase) q q := by
  refine ⟨witnessState k phase 9,?_,?_⟩
  · have h := walk_of_edges (witnessState k phase) 9
      (by intro i hi; exact witness_edges k phase hk i (by omega))
    rwa [witness_root_state] at h
  · have h := witness_edges k phase hk 9 (by decide)
    rwa [show 9+1=10 by rfl,witness_loop_state] at h

theorem base_four_reachable_cycle (k phase : Nat) (hk : 0 < k) :
    ReachableCycle (PositionEdge 4 (6*k) (clock phase)) (canonicalState (6*k) (clock phase)) := by
  obtain ⟨q,hpath,hloop⟩ := base_four_reaching_loop k phase hk
  exact ⟨q,9,1,by decide,hpath,Walk.cons hloop (Walk.nil q)⟩

end P196.PaperRepeated101100Exterior

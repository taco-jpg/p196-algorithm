import P196.UniformSixRelaxationProbe.StationaryTriplePathLift

/-!
Exact lifting of finite open stationary-triple paths.

There are n transitions and n+1 retained vertices. The terminal row is
supplied explicitly or obtained through the original node_lift theorem.
No terminal self-loop or additional outgoing edge is introduced.

All conclusions about the Nat-indexed row family have explicit finite
bounds. No physical fourth-column update or cap realization is asserted.
-/

namespace UniformSixRelaxationProbe.StationaryTripleFiniteLift

open StationaryTripleCycle StationaryTripleProjection StationaryTriplePathLift

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A finite projected path can end at any supplied bounded, valid
original representative of its terminal vertex. Each earlier source
is selected for its own outgoing edge; targets are then replaced.

The n=0 case retains only the supplied terminal row and no edge. -/
theorem finite_edge_lift_to
    (n : Nat) (p : Nat → Phase) (V : Nat → Vertex)
    (terminal : Row)
    (hterminal_project : project terminal = V n)
    (hterminal_valid : Valid (p n) terminal)
    (hedge : ∀ i, i < n → Edge (p i) (V i) (V (i+1))) :
    ∃ R : Nat → Row,
      R n = terminal ∧
      (∀ i, i ≤ n → project (R i) = V i) ∧
      (∀ i, i ≤ n → Valid (p i) (R i)) ∧
      (∀ i, i < n → Step (p i) (R i) (R (i+1))) := by
  classical
  have witness (i : Fin n) :
      ∃ a b : Row,
        project a = V i.val ∧
        project b = V (i.val+1) ∧
        Step (p i.val) a b :=
    edge_lift (p i.val) (V i.val) (V (i.val+1))
      (hedge i.val i.isLt)
  let A : Fin n → Row :=
    fun i => Classical.choose (witness i)
  let B : Fin n → Row :=
    fun i => Classical.choose (Classical.choose_spec (witness i))
  have selected (i : Fin n) :
      project (A i) = V i.val ∧
      project (B i) = V (i.val+1) ∧
      Step (p i.val) (A i) (B i) := by
    dsimp only [A, B]
    exact Classical.choose_spec
      (Classical.choose_spec (witness i))
  let R : Nat → Row :=
    fun i => if hi : i < n then A ⟨i,hi⟩ else terminal
  have hproject (i : Nat) (hi : i ≤ n) :
      project (R i) = V i := by
    by_cases hlt : i < n
    · simpa only [R, dif_pos hlt] using (selected ⟨i,hlt⟩).1
    · have hieq : i = n := by omega
      subst i
      simpa only [R, dif_neg (Nat.lt_irrefl n)] using hterminal_project
  have hvalid (i : Nat) (hi : i ≤ n) :
      Valid (p i) (R i) := by
    by_cases hlt : i < n
    · simpa only [R, dif_pos hlt] using (selected ⟨i,hlt⟩).2.2.1
    · have hieq : i = n := by omega
      subst i
      simpa only [R, dif_neg (Nat.lt_irrefl n)] using hterminal_valid
  refine ⟨R, ?_, hproject, hvalid, ?_⟩
  · simp only [R, dif_neg (Nat.lt_irrefl n)]
  · intro i hi
    have hsource : R i = A ⟨i,hi⟩ := by
      simp only [R, dif_pos hi]
    have htarget : project (B ⟨i,hi⟩) = project (R (i+1)) :=
      (selected ⟨i,hi⟩).2.1.trans
        (hproject (i+1) (by omega)).symm
    have hnextvalid := hvalid (i+1) (by omega)
    rcases hnextvalid with ⟨_, _, _, hv, hlow, _⟩
    rw [hsource]
    exact step_replace_target
      (p i) (A ⟨i,hi⟩) (B ⟨i,hi⟩) (R (i+1))
      (selected ⟨i,hi⟩).2.2 htarget hv hlow

/-- The terminal representative is supplied by the original node_lift
API, including when the open path has zero transitions. -/
theorem finite_edge_lift
    (n : Nat) (p : Nat → Phase) (V : Nat → Vertex)
    (hterminal : ValidNode (p n) (V n))
    (hedge : ∀ i, i < n → Edge (p i) (V i) (V (i+1))) :
    ∃ R : Nat → Row,
      (∀ i, i ≤ n → project (R i) = V i) ∧
      (∀ i, i ≤ n → Valid (p i) (R i)) ∧
      (∀ i, i < n → Step (p i) (R i) (R (i+1))) := by
  obtain ⟨terminal, hp, hv⟩ := node_lift (p n) (V n) hterminal
  obtain ⟨R, _, hproject, hvalid, hstep⟩ :=
    finite_edge_lift_to n p V terminal hp hv hedge
  exact ⟨R, hproject, hvalid, hstep⟩

/-- Exact finite open-path equivalence with terminal validity explicit.
No relationship between phase labels is required for the abstract
labeled relation; temporal consumers retain their own phase clock. -/
theorem finite_edge_lift_iff
    (n : Nat) (p : Nat → Phase) (V : Nat → Vertex) :
    (ValidNode (p n) (V n) ∧
      (∀ i, i < n → Edge (p i) (V i) (V (i+1)))) ↔
    ∃ R : Nat → Row,
      (∀ i, i ≤ n → project (R i) = V i) ∧
      (∀ i, i ≤ n → Valid (p i) (R i)) ∧
      (∀ i, i < n → Step (p i) (R i) (R (i+1))) := by
  constructor
  · rintro ⟨hterminal, hedge⟩
    exact finite_edge_lift n p V hterminal hedge
  · rintro ⟨R, hproject, hvalid, hstep⟩
    constructor
    · have ht := valid_project (p n) (R n) (hvalid n (Nat.le_refl n))
      rw [hproject n (Nat.le_refl n)] at ht
      exact ht
    · intro i hi
      have he := step_project (p i) (R i) (R (i+1)) (hstep i hi)
      rw [hproject i (by omega), hproject (i+1) (by omega)] at he
      exact he

/-- All original five-row filters whose complete windows lie inside
the open path transfer to the same lifted Row family. No wrapping
window or extra transition is silently introduced. -/
theorem finite_certificate_lift
    (n : Nat) (p : Nat → Phase) (A : Nat → Row)
    (hterminal : ValidNode (p n) (project (A n)))
    (hedge : ∀ i, i < n →
      Edge (p i) (project (A i)) (project (A (i+1))))
    (hfilters : ∀ i, i+4 ≤ n →
      Filters (p i) (A i) (A (i+1)) (A (i+2))
        (A (i+3)) (A (i+4))) :
    ∃ R : Nat → Row,
      (∀ i, i ≤ n → project (R i) = project (A i)) ∧
      (∀ i, i ≤ n → Valid (p i) (R i)) ∧
      (∀ i, i < n → Step (p i) (R i) (R (i+1))) ∧
      (∀ i, i+4 ≤ n →
        Certificate (p i) (R i) (R (i+1)) (R (i+2))
          (R (i+3)) (R (i+4))) := by
  obtain ⟨R, hproject, hvalid, hstep⟩ :=
    finite_edge_lift n p (fun i => project (A i)) hterminal hedge
  refine ⟨R, hproject, hvalid, hstep, ?_⟩
  intro i hi
  refine ⟨hstep i (by omega), ?_⟩
  exact
    (filters_replace (p i)
      (R i) (R (i+1)) (R (i+2)) (R (i+3)) (R (i+4))
      (A i) (A (i+1)) (A (i+2)) (A (i+3)) (A (i+4))
      (hproject i (by omega))
      (hproject (i+1) (by omega))
      (hproject (i+2) (by omega))
      (hproject (i+3) (by omega))
      (hproject (i+4) hi)).mpr
      (hfilters i hi)

#print axioms finite_edge_lift_to
#print axioms finite_edge_lift
#print axioms finite_edge_lift_iff
#print axioms finite_certificate_lift

end UniformSixRelaxationProbe.StationaryTripleFiniteLift

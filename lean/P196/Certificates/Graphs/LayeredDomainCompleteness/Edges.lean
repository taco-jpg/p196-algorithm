import P196.Certificates.Graphs.LayeredDomainCompleteness.Basic

/-! Every edge between retained adjacent-layer values occurs on a complete
anchored path. The statement uses the supplied relation without strengthening
it, so an application to a relaxation remains a statement about that relaxation.
-/

namespace LayeredDomainCompleteness

set_option Elab.async false
set_option maxHeartbeats 800000

universe u

/-- Two anchored paths can be spliced across any prescribed edge whose two
endpoints are retained. This includes the final edge into the anchored endpoint.
-/
theorem every_edge_on_anchored_path {α : Type u}
    (T : Nat) (D : Nat → α → Prop) (E : Nat → α → α → Prop) (root : α)
    (hzero : ∀ x, D 0 x → x = root)
    (hend : ∀ x, D T x → x = root)
    (hpred : PredecessorSupported T D E)
    (hsucc : SuccessorSupported T D E)
    (t : Nat) (ht : t < T) (x y : α)
    (hx : D t x) (hy : D (t + 1) y) (hxy : E t x y) :
    ∃ p : Nat → α,
      p 0 = root ∧ p T = root ∧ p t = x ∧ p (t + 1) = y ∧
      (∀ i, i ≤ T → D i (p i)) ∧
      (∀ i, i < T → E i (p i) (p (i + 1))) := by
  obtain ⟨p, hp0, _, hpx, hpD, hpE⟩ :=
    every_value_on_anchored_path T D E root hzero hend hpred hsucc
      t (by omega) x hx
  obtain ⟨q, _, hqT, hqy, hqD, hqE⟩ :=
    every_value_on_anchored_path T D E root hzero hend hpred hsucc
      (t + 1) (by omega) y hy
  let s : Nat → α := fun i => if i ≤ t then p i else q i
  have s_left : ∀ i, i ≤ t → s i = p i := by
    intro i hi
    simp only [s, if_pos hi]
  have s_right : ∀ i, t < i → s i = q i := by
    intro i hi
    have hn : ¬ i ≤ t := by omega
    simp only [s, if_neg hn]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s_left 0 (Nat.zero_le t)]
    exact hp0
  · rw [s_right T ht]
    exact hqT
  · rw [s_left t (Nat.le_refl t)]
    exact hpx
  · rw [s_right (t + 1) (by omega)]
    exact hqy
  · intro i hi
    by_cases hleft : i ≤ t
    · rw [s_left i hleft]
      exact hpD i hi
    · rw [s_right i (by omega)]
      exact hqD i hi
  · intro i hi
    by_cases hbefore : i < t
    · rw [s_left i (by omega), s_left (i + 1) (by omega)]
      exact hpE i hi
    · by_cases he : i = t
      · subst i
        rw [s_left t (Nat.le_refl t), s_right (t + 1) (by omega), hpx, hqy]
        exact hxy
      · rw [s_right i (by omega), s_right (i + 1) (by omega)]
        exact hqE i hi

#print axioms every_edge_on_anchored_path

end LayeredDomainCompleteness

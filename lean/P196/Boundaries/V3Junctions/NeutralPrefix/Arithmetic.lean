import P196.Boundaries.V3Junctions.NeutralRegeneration.RegenerationChain

/-! Bounded coefficient arithmetic used by the complete original-splice
compatibility theorem in Compatibility.lean. -/
namespace V3NeutralPrefix

theorem neutral_third_bound (b e : Nat) (hb : b ≤ 18) (he : e ≤ 1) :
    2 + (b + e) / 10 + b % 10 ≤ 12 ∧
      (2 + (b + e) / 10 + b % 10 = 12 → b = 9 ∧ e = 1) := by
  have hf : ∀ b : Fin 19, ∀ e : Fin 2,
      2 + (b.val + e.val) / 10 + b.val % 10 ≤ 12 ∧
        (2 + (b.val + e.val) / 10 + b.val % 10 = 12 → b.val = 9 ∧ e.val = 1) := by
    decide +kernel
  exact hf ⟨b, Nat.lt_succ_of_le hb⟩ ⟨e, Nat.lt_succ_of_le he⟩

theorem neutral_odd_third (w e : Nat) (hw : w ≤ 12) (he : e ≤ 1)
    (hout : (w + e) / 10 = 1) :
    (w + e) % 10 + (w + 1) % 10 ≤ 6 ∧
      ((w + e) % 10 + (w + 1) % 10 = 5 → w = 12 ∧ e = 0) := by
  have hf : ∀ w : Fin 13, ∀ e : Fin 2, (w.val + e.val) / 10 = 1 →
      (w.val + e.val) % 10 + (w.val + 1) % 10 ≤ 6 ∧
        ((w.val + e.val) % 10 + (w.val + 1) % 10 = 5 → w.val = 12 ∧ e.val = 0) := by
    decide +kernel
  exact hf ⟨w, Nat.lt_succ_of_le hw⟩ ⟨e, Nat.lt_succ_of_le he⟩ hout

theorem neutral_return_neighbor (q e : Nat) (hq : q ≤ 6) (he : e ≤ 1)
    (hout : (5 + q + e) / 10 = 1)
    (hneighbor : (5 + q + e) % 10 + (5 + q) % 10 = 1 ∨
      (5 + q + e) % 10 + (5 + q) % 10 = 10) :
    q = 5 ∧ e = 1 ∧ (5 + q + e) % 10 + (5 + q) % 10 = 1 := by
  have hf : ∀ q : Fin 7, ∀ e : Fin 2, (5 + q.val + e.val) / 10 = 1 →
      ((5 + q.val + e.val) % 10 + (5 + q.val) % 10 = 1 ∨
        (5 + q.val + e.val) % 10 + (5 + q.val) % 10 = 10) →
      q.val = 5 ∧ e.val = 1 ∧ (5 + q.val + e.val) % 10 + (5 + q.val) % 10 = 1 := by
    decide +kernel
  exact hf ⟨q, Nat.lt_succ_of_le hq⟩ ⟨e, Nat.lt_succ_of_le he⟩ hout hneighbor

theorem neutral_predecessor_nine (a e : Nat) (ha : a ≤ 18) (he : e ≤ 1)
    (hout : a + e < 10)
    (himage : (a + e) % 10 + (a + 1) % 10 = 9) :
    (a = 4 ∨ a = 9) ∧ e = 0 := by
  have hf : ∀ a : Fin 19, ∀ e : Fin 2, a.val + e.val < 10 →
      (a.val + e.val) % 10 + (a.val + 1) % 10 = 9 →
      (a.val = 4 ∨ a.val = 9) ∧ e.val = 0 := by
    decide +kernel
  exact hf ⟨a, Nat.lt_succ_of_le ha⟩ ⟨e, Nat.lt_succ_of_le he⟩ hout himage

#print axioms neutral_third_bound
#print axioms neutral_odd_third
#print axioms neutral_return_neighbor
#print axioms neutral_predecessor_nine
end V3NeutralPrefix

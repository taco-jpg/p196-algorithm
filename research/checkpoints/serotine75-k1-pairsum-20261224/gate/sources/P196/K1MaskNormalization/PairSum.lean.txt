import P196.K1MaskNormalization.ClearBit

/-!
Exact unbounded mask semantics of the original K1 pairSum loop in
calculation/decimal_frontier/lattice_formats/agent4_mask_soundness/kinkdfs_mask.cpp,
Git blob e84723cbd3d0d0c4321701227a2d623895af86e6.
The independent-input masks may overapproximate physical correlations.
-/
namespace P196.K1MaskNormalization.PairSum

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Original sparse loop, with its OR accumulator factored out. -/
def pairSum (a z : Nat) : Nat :=
  if _ha : a = 0 then 0
  else (z <<< ctz a) ||| pairSum (clear a) z
termination_by a
decreasing_by exact clear_lt _ha

theorem has_shift_iff (z d k : Nat) :
    has (z <<< d) k ↔ ∃ y, has z y ∧ k = d + y := by
  simp only [has, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hdk, hz⟩
    exact ⟨k - d, hz, by omega⟩
  · rintro ⟨y, hz, hky⟩
    subst k
    refine ⟨by omega, ?_⟩
    have hcancel : d + y - d = y := by omega
    simpa only [hcancel] using hz

/-- Exact independent-input sum semantics of the original bit-clearing loop. -/
theorem pairSum_spec (a z k : Nat) :
    has (pairSum a z) k ↔
      ∃ x y, has a x ∧ has z y ∧ k = x + y := by
  induction a using Nat.strongRecOn generalizing z k with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      simp [pairSum, has]
    · rw [pairSum, dif_neg ha]
      simp only [has, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · intro h
        rcases h with hshift | hrest
        · obtain ⟨y, hy, hky⟩ := (has_shift_iff z (ctz a) k).mp hshift
          exact ⟨ctz a, y, ctz_has ha, hy, hky⟩
        · obtain ⟨x, y, hx, hy, hky⟩ := (ih (clear a) (clear_lt ha) z k).mp hrest
          exact ⟨x, y, ((has_clear_iff ha).mp hx).1, hy, hky⟩
      · rintro ⟨x, y, hx, hy, hky⟩
        by_cases hxd : x = ctz a
        · apply Or.inl
          apply (has_shift_iff z (ctz a) k).mpr
          exact ⟨y, hy, by simpa [hxd] using hky⟩
        · apply Or.inr
          apply (ih (clear a) (clear_lt ha) z k).mpr
          exact ⟨x, y, (has_clear_iff ha).mpr ⟨hx, hxd⟩, hy, hky⟩

/-- Concrete correlated input pairs are retained by the independent masks. -/
theorem pairSum_sound {a z x y : Nat} (hx : has a x) (hy : has z y) :
    has (pairSum a z) (x + y) :=
  (pairSum_spec a z (x + y)).mpr ⟨x, y, hx, hy, rfl⟩

theorem has_index_lt {a b x : Nat} (ha : a < 2 ^ b) (hx : has a x) : x < b := by
  by_cases hxb : x < b
  · exact hxb
  · have hbx : b ≤ x := by omega
    have hax : a < 2 ^ x :=
      Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.zero_lt_two hbx)
    have hf := Nat.testBit_lt_two_pow hax
    change a.testBit x = true at hx
    rw [hx] at hf
    contradiction

/-- Legal normalized-digit masks produce only legal pairword coefficients. -/
theorem pairSum_lt {a z b : Nat} (hb : 0 < b)
    (ha : a < 2 ^ b) (hz : z < 2 ^ b) :
    pairSum a z < 2 ^ (2 * b - 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  cases hbit : (pairSum a z).testBit k with
  | false => rfl
  | true =>
    obtain ⟨x, y, hx, hy, hky⟩ := (pairSum_spec a z k).mp hbit
    have hxb := has_index_lt ha hx
    have hyb := has_index_lt hz hy
    omega

/-- The accumulator form preserves the literal C++ update order. -/
def pairSumAcc (a z v : Nat) : Nat :=
  if _ha : a = 0 then v
  else pairSumAcc (clear a) z (v ||| (z <<< ctz a))
termination_by a
decreasing_by exact clear_lt _ha

theorem pairSumAcc_eq (a z v : Nat) :
    pairSumAcc a z v = v ||| pairSum a z := by
  induction a using Nat.strongRecOn generalizing z v with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      simp [pairSumAcc, pairSum]
    · rw [pairSumAcc, dif_neg ha, pairSum, dif_neg ha]
      rw [ih (clear a) (clear_lt ha)]
      exact Nat.or_assoc _ _ _

theorem pairSumAcc_zero_spec (a z k : Nat) :
    has (pairSumAcc a z 0) k ↔
      ∃ x y, has a x ∧ has z y ∧ k = x + y := by
  simpa [pairSumAcc_eq] using pairSum_spec a z k

#print axioms pairSum_spec
#print axioms pairSum_sound
#print axioms pairSum_lt
#print axioms pairSumAcc_eq
#print axioms pairSumAcc_zero_spec

end P196.K1MaskNormalization.PairSum

import P196.N76LiteralBridge.TraceRealization

/-! Convert physical witnesses on the decoded lists back to the full
addressed predicate. No truncation at unequal zip lengths is allowed. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem lookup_cell {α : Type} (f : Nat → α) (s n j : Nat) :
    (cells f s n)[j]? = if j < n then some (f (s+j)) else none := by
  induction n generalizing s j with
  | zero => simp [cells]
  | succ n ih =>
    cases j with
    | zero => simp [cells]
    | succ j =>
      have he : s + 1 + j = s + (j+1) := by omega
      simp only [cells, List.getElem?_cons_succ, ih, Nat.succ_lt_succ_iff, he]

theorem cell_mem {α : Type} (f : Nat → α) (n j : Nat) (h : j < n) :
    f j ∈ cells f 0 n := by
  exact List.mem_iff_getElem?.mpr ⟨j, by rw [lookup_cell, if_pos h, Nat.zero_add]⟩

private theorem append_one {α : Type} (f : Nat → α) (s n : Nat) :
    cells f s (n+1) = cells f s n ++ [f (s+n)] := by
  induction n generalizing s with
  | zero => simp [cells]
  | succ n ih =>
    have he : s + 1 + n = s + (n+1) := by omega
    change f s :: cells f (s+1) (n+1) = f s :: (cells f (s+1) n ++ [f (s+(n+1))])
    rw [ih, he]

theorem backward_cells {α : Type} (f : Nat → α) (n : Nat) :
    backCells f n = (cells f 0 n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [backCells, ih, append_one, List.reverse_append]
    simp

private theorem list_images (q : Nat → Nat) (s n : Nat) :
    castWord (cells q s n) = cells (fun j => (q j : Int)) s n := by
  apply List.ext_getElem?
  intro i
  simp only [castWord, List.getElem?_map, lookup_cell]
  split <;> rfl

private theorem forward (q c : Nat → Nat) (s n : Nat)
    (h : CarryRows (cells q s n) (cells c s (n+1))) :
    (∀ j, s ≤ j → j < s+n → 0 ≤ (q j : Int) + c j - 10 * c (j+1) ∧
      (q j : Int) + c j - 10 * c (j+1) ≤ 9) ∧
    residuals (cells q s n) (cells c s (n+1)) =
      cells (fun j => (q j : Int) + c j - 10 * c (j+1)) s n := by
  induction n generalizing s with
  | zero => exact ⟨by intros; omega, rfl⟩
  | succ n ih =>
    obtain ⟨h0, h9, htail⟩ := h
    obtain ⟨hd, hr⟩ := ih (s+1) htail
    constructor
    · intro j hjs hj
      by_cases hj' : j = s
      · subst j; exact ⟨h0, h9⟩
      · exact hd _ (by omega) (by omega)
    · exact congrArg (List.cons ((q s : Int) + c s - 10 * c (s+1))) hr

private theorem backward (q c : Nat → Nat) (n : Nat)
    (h : CarryRows (backCells q n) (backCells c (n+1))) :
    (∀ j, j < n → 0 ≤ (q j : Int) + c (j+1) - 10 * c j ∧
      (q j : Int) + c (j+1) - 10 * c j ≤ 9) ∧
    residuals (backCells q n) (backCells c (n+1)) =
      backCells (fun j => (q j : Int) + c (j+1) - 10 * c j) n := by
  induction n with
  | zero => exact ⟨by intros; omega, rfl⟩
  | succ n ih =>
    obtain ⟨h0, h9, htail⟩ := h
    obtain ⟨hd, hr⟩ := ih htail
    constructor
    · intro j hj
      by_cases hj' : j = n
      · subst j; exact ⟨h0, h9⟩
      · exact hd _ (by omega)
    · exact congrArg (List.cons ((q n : Int) + c (n+1) - 10 * c n)) hr

private theorem equal_sum_rows (A B C : List Int) (h : A.length = B.length)
    (hs : List.zipWith (· + ·) A B = C) : SumRows A B C := by
  subst C
  induction A generalizing B with
  | nil => cases B <;> simp_all [SumRows]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B => exact ⟨rfl, ih _ (by simpa using h)⟩

def Aligned (z : Nat → Nat) (t : Nat) : Prop :=
  Realized (tableFrame (t%76)) (qCells z t) (qCells z (t+1)) (lowCarries z t) (highCarries z t)

private theorem low_last (z : Nat → Nat) (t : Nat) :
    (lowCarries z t).getLastD 0 = lowValue z t 64 := by
  unfold lowCarries
  rw [append_one (lowValue z t) 0 64, List.getLastD_concat]

private theorem high_last (z : Nat → Nat) (t : Nat) :
    (highCarries z t).getLastD 0 = highValue z t 0 := by
  unfold highCarries
  rw [backward_cells, cells, List.reverse_cons, List.getLastD_concat]

private theorem digit_columns (z : Nat → Nat) (t : Nat) (h : Aligned z t) :
    (∀ j, j < 64 → 0 ≤ lowResidual z t j ∧ lowResidual z t j ≤ 9) ∧
    (∀ j, j < 64 → 0 ≤ highResidual z t j ∧ highResidual z t j ≤ 9) ∧
    SumRows (lowColumns z t) (highColumns z t) (targetColumns z t) := by
  have hb := h.rowsH
  unfold qCells at hb
  rw [← backward_cells] at hb
  obtain ⟨dl, rl⟩ := forward (qValue z t) (lowValue z t) 0 64 h.rowsL
  obtain ⟨dh, rh⟩ := backward (qValue z t) (highValue z t) 64 hb
  refine ⟨fun j hj => dl j (Nat.zero_le _) hj, dh, ?_⟩
  obtain ⟨hl, hh, _⟩ := flat_output_width z t
  apply equal_sum_rows _ _ _ (hl.trans hh.symm)
  have hw := h.windowEq
  unfold linearWindow at hw
  rw [low_last, high_last] at hw
  unfold qCells lowCarries highCarries at hw
  rw [rl, ← backward_cells (qValue z t), rh, backward_cells, List.reverse_reverse] at hw
  simp only [List.append_assoc, castWord, List.map_append] at hw
  unfold lowColumns highColumns targetColumns
  rw [← list_images]
  exact hw

theorem aligned_flat (z : Nat → Nat) (h : ∀ t, t < 228 → Aligned z t) : FlatRows z := by
  constructor
  · intro t ht j hj
    exact (h t ht).boundedQ _ (cell_mem _ 64 _ hj)
  · intro t ht j hj
    exact (h t ht).bitsL _ (cell_mem _ 65 _ (by omega))
  · intro t ht j hj
    apply (h t ht).bitsH
    unfold highCarries
    rw [backward_cells, List.mem_reverse]
    exact cell_mem _ 65 _ (by omega)
  · intro t ht; exact (h t ht).sourceL
  · intro t ht; exact (h t ht).sourceH
  · intro t ht hp
    have h0 := (h t ht).gateH.1 hp
    rw [high_last] at h0
    exact Nat.le_of_eq h0.symm
  · intro t ht hp
    have h1 := (h t ht).gateH.2 hp
    rw [high_last] at h1
    exact Nat.le_of_eq h1
  · intro t ht hp
    have h0 := (h t ht).gateL.1 hp
    rw [low_last] at h0
    exact Nat.le_of_eq h0.symm
  · intro t ht hp
    have h1 := (h t ht).gateL.2 hp
    rw [low_last] at h1
    exact Nat.le_of_eq h1
  · intro t ht; exact (digit_columns z t (h t ht)).1
  · intro t ht; exact (digit_columns z t (h t ht)).2.1
  · intro t ht; exact (digit_columns z t (h t ht)).2.2

#print axioms lookup_cell
#print axioms cell_mem
#print axioms backward_cells
#print axioms aligned_flat
end N76LiteralBridge.FlatComplete

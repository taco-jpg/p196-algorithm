import P196.ThreeLapSeamCycles.OddNormalization.RowSupport.OriginalRow
import P196.ScalarCapChecks240.Tail

/-! Bind the original clock-zero W20 edge to d64b's unchanged eight-field
physical-cell relation, including both actual boundary carries. -/
namespace W20ScalarT240.JointChargeSupport
open N228OddCellJoin N228OddRowSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def lowCarry (t : Nat) (Q : List Nat) (j : Nat) : Nat :=
  (norm (Q.take j) (leftLow t (cut t))).2

def highCarry (t : Nat) (Q : List Nat) (j : Nat) : Nat :=
  (norm (Q.drop j).reverse (scalarCarry t)).2

def lowDigit (t : Nat) (Q : List Nat) (j : Nat) : Nat :=
  (Q.getD j 0 + lowCarry t Q j) % 10

def highDigit (t : Nat) (Q : List Nat) (j : Nat) : Nat :=
  (Q.getD j 0 + highCarry t Q (j + 1)) % 10

def physicalRow (t : Nat) (src dst : List Nat) (j : Nat) : List Nat :=
  rowAt (fun i => src.getD i 0) (lowCarry t src) (highCarry t src)
    (lowDigit t src) (highDigit t src) (fun i => dst.getD i 0) j

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem low_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    lowCarry t Q (j + 1) = (Q.getD j 0 + lowCarry t Q j) / 10 := by
  unfold lowCarry
  rw [List.take_succ_eq_append_getElem hj, norm_append_eq, getD_at Q j hj]
  rfl

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem norm_digit_at (Q : List Nat) (c j : Nat) (hj : j < Q.length) :
    (norm Q c).1.getD j 0 =
      (Q.getD j 0 + (norm (Q.take j) c).2) % 10 := by
  induction Q generalizing c j with
  | nil => simp at hj
  | cons x Q ih =>
      cases j with
      | zero => rfl
      | succ j =>
          change (norm Q ((x + c) / 10)).1.getD j 0 =
            (Q.getD j 0 + (norm (Q.take j) ((x + c) / 10)).2) % 10
          exact ih ((x + c) / 10) j (by simpa using hj)

private theorem reverse_norm_cons (x : Nat) (Q : List Nat) (c : Nat) :
    (norm (x :: Q).reverse c).1.reverse =
      ((x + (norm Q.reverse c).2) % 10) :: (norm Q.reverse c).1.reverse := by
  simp only [List.reverse_cons, norm_append_eq, norm, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]

private theorem reverse_norm_digit_at (Q : List Nat) (c j : Nat)
    (hj : j < Q.length) :
    (norm Q.reverse c).1.reverse.getD j 0 =
      (Q.getD j 0 + (norm (Q.drop (j + 1)).reverse c).2) % 10 := by
  induction Q generalizing c j with
  | nil => simp at hj
  | cons x Q ih =>
      rw [reverse_norm_cons]
      cases j with
      | zero => rfl
      | succ j =>
          change (norm Q.reverse c).1.reverse.getD j 0 =
            (Q.getD j 0 + (norm (Q.drop (j + 1)).reverse c).2) % 10
          exact ih c j (by simpa using hj)

private theorem clock_zero_advance (t : Nat) (h : clock t = 0) :
    advance t = 0 := by
  have he : t % 2 ≠ 0 := by
    intro he
    simp [clock, he] at h
  have ha : t % 4 ≠ 0 := by omega
  simp [advance, ha]

private theorem low_carry_bound (t : Nat) (Q : List Nat)
    (hQ : ∀ x ∈ Q, x ≤ 18) (j : Nat) : lowCarry t Q j < 2 := by
  have h := norm_carry_le_one (Q.take j) (leftLow t (cut t))
    (fun x hx => hQ x (List.mem_of_mem_take hx)) (leftLow_le_one _ _)
  exact Nat.lt_succ_of_le h

private theorem high_carry_bound (t : Nat) (Q : List Nat)
    (hQ : ∀ x ∈ Q, x ≤ 18) (j : Nat) : highCarry t Q j < 2 := by
  have h := norm_carry_le_one (Q.drop j).reverse (scalarCarry t)
    (fun x hx => hQ x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
    (scalarCarry_le_one t)
  exact Nat.lt_succ_of_le h

/-- Each actual original clock-zero cell satisfies the exact old three relations.
The source, both digits, four carry occurrences and target stay shared. -/
theorem edge_original_cell (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (j : Nat) (hj : j < width) :
    OriginalCell (fun i => src.getD i 0) (lowCarry t src) (highCarry t src)
      (lowDigit t src) (highDigit t src) (fun i => dst.getD i 0) j := by
  have ha := clock_zero_advance t hg
  have hh := h
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, hout⟩
  have hsrc : ∀ x ∈ src, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  have hj' : j < src.length := by omega
  have hq : src.getD j 0 < 19 := by
    have hmem : src.getD j 0 ∈ src := by
      rw [getD_at src j hj']
      exact List.getElem_mem hj'
    have hbq := hsrc _ hmem
    omega
  have hz : dst.getD j 0 = lowDigit t src j + highDigit t src j := by
    simp only [ha, Nat.zero_ne_one, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at hout
    have heq : (rawWindow width t src).take width = dst := hout.1
    rw [← heq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    change (rawWindow width t src).getD j 0 = _
    rw [rawWindow_getD width t j src hj, if_pos hg,
      norm_digit_at src _ j hj', reverse_norm_digit_at src _ j hj']
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (normalization_mem_iff _ _ _ _).mpr
      ⟨hq, low_carry_bound t src hsrc j, rfl, low_carry_step t src j hj'⟩
  · exact (normalization_mem_iff _ _ _ _).mpr
      ⟨hq, high_carry_bound t src hsrc (j + 1), rfl, high_carry_step t src j hj'⟩
  · exact (sum_mem_iff _ _ _).mpr
      ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hz⟩

/-- Boundary states are the actual original ports; no existential carry is chosen. -/
theorem edge_physical_data (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) :
    src.length = width ∧ dst.length = width ∧
      lowCarry t src 0 = leftLow t (cut t) ∧
      highCarry t src 0 = leftHigh t (cut t) ∧
      lowCarry t src width = scalarCarry t ∧
      highCarry t src width = scalarCarry t := by
  have hh := h
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hd⟩, _⟩, _⟩, hlo⟩, hhi⟩, _⟩
  refine ⟨hs, hd, rfl, ?_, ?_, ?_⟩
  · simpa only [highCarry, List.drop_zero] using hhi
  · simpa only [lowCarry, ← hs, List.take_length] using hlo
  · simp only [highCarry, ← hs, List.drop_length, List.reverse_nil, norm]

/-- The actual endpoint carry codes belong to the four-state physical domain. -/
theorem edge_boundary_codes_lt (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) :
    stateCode (leftLow t (cut t)) (leftHigh t (cut t)) < 4 ∧
      stateCode (scalarCarry t) (scalarCarry t) < 4 := by
  have hh := h
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hb⟩, _⟩, _⟩, hhi⟩, _⟩
  have hsrc : ∀ x ∈ src, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  have hhbound := high_carry_bound t src hsrc 0
  have hlbound := leftLow_le_one t (cut t)
  have hscalar := scalarCarry_le_one t
  have hport : highCarry t src 0 = leftHigh t (cut t) := by
    simpa only [highCarry, List.drop_zero] using hhi
  rw [hport] at hhbound
  unfold stateCode
  omega

#print axioms edge_original_cell
#print axioms edge_physical_data
#print axioms edge_boundary_codes_lt
end W20ScalarT240.JointChargeSupport

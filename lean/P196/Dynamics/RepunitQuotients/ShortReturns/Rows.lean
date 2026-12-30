import P196.Dynamics.RepunitQuotients.Renewal.Renewal

/-! The two symbolic carry edges for the repaired Y13 three-addition construction. -/

namespace PaperX07ShortReturns

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

def shortRow : Nat → Row
  | 0 => ⟨[14, 9], [9], [9], [4], none, 1⟩
  | 1 => ⟨[5, 4], [9], [9], [14], some 8, 0⟩
  | _ => ⟨[10, 9], [9], [9], [8], some 18, 1⟩

def shortEdge : Nat → PaperX07Renewal.Edge
  | 0 => ⟨⟨1, 0, 9, true⟩, ⟨1, 0, 9, true⟩, ⟨1, 0, 9, true⟩, ⟨1, 0, 9, true⟩,
      ⟨0, 0, 4, true⟩, [0, 0], [0], [0], [0], [14], some 8⟩
  | _ => ⟨⟨0, 1, 0, true⟩, ⟨0, 1, 5, true⟩, ⟨0, 1, 0, true⟩, ⟨0, 1, 0, true⟩,
      ⟨1, 0, 4, true⟩, [0, 1], [1], [1], [0], [8], some 18⟩

theorem short_table_checked : ∀ t : Fin 2,
    edgeCheck (shortRow t.val) (shortRow (t.val + 1)) (shortEdge t.val) = true ∧
    TAccept 10 (shortRow t.val).gamma (shortRow t.val).mid (shortEdge t.val).centreOut
      (shortEdge t.val).endState true ∧ TargetShape (shortRow t.val) (shortRow (t.val + 1)) (shortEdge t.val) := by
  decide +kernel

def rowWord (t k : Nat) : List Nat := word (shortRow t) (List.replicate k false)

theorem short_blocks (t k : Nat) :
    blocks (shortRow t) (List.replicate k false) = List.replicate k 9 := by
  have hx : (shortRow t).X = [9] := by cases t with | zero => rfl | succ t => cases t <;> rfl
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, blocks, Bool.false_eq_true, if_false, hx, ih]; rfl

theorem row_step (t k : Nat) (ht : t < 2) :
    ¬ IsPal 10 (val 10 (rowWord t k)) ∧ step 10 (val 10 (rowWord t k)) = val 10 (rowWord (t + 1) k) := by
  have hc := short_table_checked ⟨t, ht⟩
  exact pump_numeric hc.1 hc.2.1 (targetShape_sound hc.2.2) _

theorem row_two_steps (k : Nat) : orbit 10 (val 10 (rowWord 0 k)) 2 = val 10 (rowWord 2 k) := by
  change step 10 (step 10 (val 10 (rowWord 0 k))) = _
  rw [(row_step 0 k (by omega)).2, (row_step 1 k (by omega)).2]

def finalDigits (k : Nat) : List Nat :=
  List.replicate (k + 2) 0 ++ ([9, 8] ++ (List.replicate (k + 2) 9 ++ [0, 1]))

theorem final_normalization (k : Nat) :
    norm 10 (rowWord 2 k) 0 =
      (List.replicate (k + 2) 0 ++ ([9, 8] ++ (List.replicate (k + 2) 9 ++ [0])), 1) := by
  have h9 (n : Nat) (c : Nat) (hc : c ≤ 1) := norm_replicate_neutral 10 (by omega) n c hc
  have h0 : norm 10 [10, 9] 0 = ([0, 0], 1) := by decide +kernel
  have h1 : norm 10 [8, 18, 8] 1 = ([9, 8, 9], 0) := by decide +kernel
  have h2 : norm 10 [9, 10] 0 = ([9, 0], 1) := by decide +kernel
  have hw : rowWord 2 k = [10, 9] ++ (List.replicate k 9 ++
      ([8, 18, 8] ++ (List.replicate k 9 ++ [9, 10]))) := by
    unfold rowWord word half
    rw [short_blocks]
    simp [shortRow, optList, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [hw, norm_append, h0]
  simp only [norm_append, h9 k 1 (by omega), h9 k 0 (by omega), h1, h2,
    Nat.reduceSub, Nat.reduceMul]
  have h00 : [0, 0] = List.replicate 2 0 := rfl
  rw [h00, ← List.append_assoc (List.replicate 2 0) (List.replicate k 0),
    List.replicate_append_replicate]
  simp only [List.cons_append, List.nil_append]
  have hn : 2 + k = k + 2 := by omega
  rw [hn]
  congr 4
  change 9 :: (List.replicate k 9 ++ [9, 0]) = List.replicate (k + 2) 9 ++ [0]
  rw [show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
  congr 1
  rw [List.replicate_succ']
  change List.replicate k 9 ++ [9, 0] = (List.replicate k 9 ++ [9]) ++ [0]
  rw [List.append_assoc]
  rfl

theorem final_actual_digits (k : Nat) : digits 10 (val 10 (rowWord 2 k)) = finalDigits k := by
  have h := digits_of_norm 10 (by omega) (rowWord 2 k) _ 1 (final_normalization k) (by omega) (by omega)
  simpa [finalDigits, List.append_assoc] using h

private theorem zero_value (n : Nat) : val 10 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem final_value (k : Nat) :
    val 10 (rowWord 2 k) = (10 ^ (k + 4) - 1) * (11 * 10 ^ (k + 2)) := by
  have hd := congrArg (val 10) (final_actual_digits k)
  rw [val_digits 10 (by omega)] at hd
  rw [hd]
  have hn := nines_value (k + 2)
  have hp : 10 ^ (k + 4) = 100 * 10 ^ (k + 2) := by
    rw [show k + 4 = (k + 2) + 2 by omega, Nat.pow_add]
    simp [Nat.mul_comm]
  rw [hp]
  have hinside : val 10 ([9, 8] ++ (List.replicate (k + 2) 9 ++ [0, 1])) =
      11 * (100 * 10 ^ (k + 2) - 1) := by
    rw [val_append, val_append]
    simp only [val, List.length_cons, List.length_nil, List.length_replicate,
      Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.mul_zero, Nat.add_zero,
      Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  unfold finalDigits
  rw [val_append, zero_value, List.length_replicate, Nat.zero_add]
  rw [hinside]
  ac_rfl

theorem final_nonpal (k : Nat) : ¬ IsPal 10 (val 10 (rowWord 2 k)) := by
  intro hp
  unfold IsPal at hp
  rw [final_actual_digits] at hp
  have hh := congrArg List.head? hp
  simp [finalDigits, List.reverse_append, List.reverse_replicate, List.replicate_succ] at hh

end PaperX07ShortReturns

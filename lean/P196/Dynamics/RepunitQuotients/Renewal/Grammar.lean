import P196.Dynamics.RepunitQuotients.Renewal.Terminal

/-!
# Constructive source grammar for every covered X07 width

The count list is `u` zeroes, then `v`, then `u` zeroes. This is the subclass used by
the paper to cover every even width at least 42. We prove the complete pair-word identity,
including the movable cuts used by the carry table; no numeric orbit is assumed here.
-/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

def blockString (u v : Nat) : List Bool :=
  List.replicate u true ++ (List.replicate v false ++ List.replicate u true)

theorem blocks_append (r : Row) (a b : List Bool) :
    blocks r (a ++ b) = blocks r a ++ blocks r b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [blocks, ih, List.append_assoc]

theorem blocks_replicate (r : Row) (b : Bool) (n : Nat) :
    blocks r (List.replicate n b) = rp (if b then r.Y else r.X) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, blocks, rp, ih]

theorem width_blockString (u v : Nat) : blockWidth (blockString u v) = 16 * u + 6 * v := by
  have ha (a b : List Bool) : blockWidth (a ++ b) = blockWidth a + blockWidth b := by
    induction a with
    | nil => simp [blockWidth]
    | cons x a ih => simp [blockWidth, ih, Nat.add_assoc]
  have hr (b : Bool) (n : Nat) : blockWidth (List.replicate n b) = (if b then 8 else 6) * n := by
    induction n with
    | zero => simp [blockWidth]
    | succ n ih => simp [List.replicate_succ, blockWidth, ih, Nat.mul_succ, Nat.add_comm]
  simp only [blockString, ha, hr, if_true, Bool.false_eq_true, if_false]
  omega

theorem rp_rotate (P Q : List Nat) (n : Nat) :
    P ++ rp (Q ++ P) n = rp (P ++ Q) n ++ P := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [rp_succ, List.append_assoc]
      rw [ih]

def ecoeff : List Nat := [9, 3, 0, 18, 15, 9]
def ep : List Nat := [0, 0, 0, 9, 6, 0]
def coeffBlock (v : Nat) : List Nat := [16] ++ (rp ecoeff (v + 1) ++ [2])
def digitBlock (v : Nat) : List Nat := [7] ++ (rp ep (v + 1) ++ [0])

def naturalHalf (u v : Nat) : List Nat :=
  [16, 4, 7] ++ (rp (coeffBlock 0) u ++
    (coeffBlock v ++ (rp (coeffBlock 0) u ++ [11, 14, 2])))

def aDigits (u v a b : Nat) : List Nat :=
  [7, a, b] ++ (rp (digitBlock 0) u ++
    (digitBlock v ++ (rp (digitBlock 0) u ++ [2 + b, 5 + a, 0])))

theorem naturalHalf_eq_row (u v : Nat) : naturalHalf u v = half (row 0) (blockString u v) := by
  let P : List Nat := [16, 9, 3, 0, 18]
  let Q : List Nat := [15, 9, 2]
  let U : List Nat := [9, 3, 0, 18]
  let V : List Nat := [15, 9]
  have hB : coeffBlock 0 = P ++ Q := rfl
  have hX : (row 0).X = V ++ U := rfl
  have hY : (row 0).Y = Q ++ P := rfl
  have hL : (row 0).L = [16, 4, 7] ++ P := rfl
  have hR : (row 0).R = Q ++ [11, 14, 2] := rfl
  have hv : coeffBlock v = P ++ (rp (V ++ U) v ++ Q) := by
    unfold coeffBlock
    change [16] ++ (rp (U ++ V) (v + 1) ++ [2]) =
      ([16] ++ U) ++ (rp (V ++ U) v ++ (V ++ [2]))
    rw [rp_succ']
    have hh := rp_rotate U V v
    simp only [List.append_assoc] at hh ⊢
    rw [← List.append_assoc (rp (U ++ V) v) U, ← hh]
    simp only [List.append_assoc]
  unfold half blockString
  simp only [blocks_append, blocks_replicate]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [hX, hY, hL, hR]
  unfold naturalHalf
  rw [hB, hv]
  have hp := rp_rotate P Q u
  have hq := rp_rotate Q P u
  simp only [List.append_assoc] at hp hq ⊢
  rw [← List.append_assoc (rp (P ++ Q) u) P, ← hp]
  rw [← List.append_assoc Q (rp (P ++ Q) u), hq]
  simp only [List.append_assoc]

def comp (w : List Nat) : List Nat := w.map (9 - ·)
def compRev (w : List Nat) : List Nat := (comp w).reverse

theorem comp_length (w : List Nat) : (comp w).length = w.length := by simp [comp]
theorem compRev_length (w : List Nat) : (compRev w).length = w.length := by simp [compRev, comp]
theorem comp_append (a b : List Nat) : comp (a ++ b) = comp a ++ comp b := by simp [comp]
theorem compRev_append (a b : List Nat) : compRev (a ++ b) = compRev b ++ compRev a := by
  simp [compRev, comp, List.reverse_append]

theorem map_rp (f : Nat → Nat) (w : List Nat) (n : Nat) :
    (rp w n).map f = rp (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rp, ih]

theorem compRev_rp (w : List Nat) (n : Nat) : compRev (rp w n) = rp (compRev w) n := by
  simp only [compRev, comp, map_rp, reverse_rp]

theorem digitBlock_length (v : Nat) : (digitBlock v).length = 8 + 6 * v := by
  simp [digitBlock, length_rp, ep]
  omega

theorem digitBlock_pair (v : Nat) :
    List.zipWith (· + ·) (digitBlock v) (compRev (digitBlock v)) = coeffBlock v := by
  unfold digitBlock
  simp only [compRev_append, compRev_rp]
  have hE : List.zipWith (· + ·) ep (compRev ep) = ecoeff := rfl
  have hL : compRev [0] = [9] := rfl
  have hR : compRev [7] = [2] := rfl
  rw [hL, hR, List.append_assoc]
  rw [List.zipWith_append (by rfl : ([7] : List Nat).length = [9].length)]
  rw [List.zipWith_append (by simp [length_rp, compRev_length])]
  rw [zipWith_add_rp ep (compRev ep) (by rw [compRev_length]), hE]
  rfl

theorem aDigits_length (u v a b : Nat) : (aDigits u v a b).length = 14 + 16 * u + 6 * v := by
  simp only [aDigits, List.length_append, length_rp, digitBlock_length,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]
  omega

theorem aDigits_pair_half (u v a b : Nat) (ha : a ≤ 4) (hb : b ≤ 7) :
    List.zipWith (· + ·) (aDigits u v a b) (compRev (aDigits u v a b)) = naturalHalf u v := by
  have hhead : List.zipWith (· + ·) [7, a, b] (compRev [2 + b, 5 + a, 0]) = [16, 4, 7] := by
    have ha' : a + (9 - (5 + a)) = 4 := by omega
    have hb' : b + (9 - (2 + b)) = 7 := by omega
    simp [compRev, comp, ha', hb']
  have htail : List.zipWith (· + ·) [2 + b, 5 + a, 0] (compRev [7, a, b]) = [11, 14, 2] := by
    have ha' : 5 + a + (9 - a) = 14 := by omega
    have hb' : 2 + b + (9 - b) = 11 := by omega
    simp [compRev, comp, ha', hb']
  unfold aDigits
  simp only [compRev_append, compRev_rp, List.append_assoc]
  rw [List.zipWith_append (by simp [compRev_length])]
  rw [List.zipWith_append (by simp [length_rp, compRev_length])]
  rw [List.zipWith_append (by simp [compRev_length])]
  rw [List.zipWith_append (by simp [length_rp, compRev_length])]
  rw [hhead, htail, zipWith_add_rp _ _ (by rw [compRev_length]), digitBlock_pair, digitBlock_pair]
  rfl

/-- The paper's proposed source digits have exactly the entire row-zero pair word. -/
theorem source_digit_pairword (u v a b : Nat) (ha : a ≤ 4) (hb : b ≤ 7) :
    pairs (aDigits u v a b ++ comp (aDigits u v a b)) = word (row 0) (blockString u v) := by
  let A := aDigits u v a b
  have hH : List.zipWith (· + ·) A (compRev A) = half (row 0) (blockString u v) :=
    (aDigits_pair_half u v a b ha hb).trans (naturalHalf_eq_row u v)
  have hs := zipWith_add_reverse_swap A (compRev A) (by rw [compRev_length])
  have hR : List.zipWith (· + ·) (comp A) A.reverse = (half (row 0) (blockString u v)).reverse := by
    rw [← hH]
    simpa only [compRev, List.reverse_reverse] using hs
  unfold pairs
  rw [List.reverse_append, List.zipWith_append (by simp [comp_length])]
  change List.zipWith (· + ·) A (compRev A) ++ List.zipWith (· + ·) (comp A) A.reverse = _
  rw [hH, hR]
  rfl

end PaperX07Renewal

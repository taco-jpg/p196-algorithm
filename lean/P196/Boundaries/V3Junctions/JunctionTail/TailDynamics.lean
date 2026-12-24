import P196.Boundaries.V3Junctions.JunctionTail.Ports

/-! Exact consequences of the exact original junction splice. -/
namespace V3JunctionTail
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def lowRow (t : Nat) (J : List Nat) : List Nat :=
  (norm 10 (V t) (mweJ 10 (B t) (U t) J)).1.reverse ++
    ((norm 10 J (mwcU 10 (B t) (U t))).1.reverse ++
      (mwYU 10 (B t) (U t)).reverse)

private def highRow (t : Nat) (J : List Nat) : List Nat :=
  (norm 10 (V t).reverse (rightCarry t)).1.drop (growth t) ++
    ((norm 10 J.reverse (rightCarry t)).1 ++
      (mwXUb1 10 (B t) (U t) J (V t) (C t) ++
        (mwYUb 10 (B t) (U t) J (V t) (C t)).take (growth t)))

private theorem low_tail_index (t : Nat) (A : List Nat) (x : Nat) :
    (lowRow t (A ++ [x]))[3]? =
      some ((x + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10) := by
  unfold lowRow
  rw [List.getElem?_append_right (by simp [norm_length, (background_sizes t).2])]
  simp only [List.length_reverse, norm_length, (background_sizes t).2, Nat.sub_self]
  simp [norm_append, norm_cons, List.reverse_append, List.append_assoc]

private theorem target_tail_index (t : Nat) (A : List Nat) (x : Nat) :
    (U (t + 1) ++ ((A ++ [x]) ++ V (t + 1))).reverse[3]? = some x := by
  simp only [List.reverse_append, List.append_assoc]
  rw [List.getElem?_append_right (by simp [(background_sizes (t + 1)).2])]
  simp [(background_sizes (t + 1)).2]

theorem next_tail_lower_bound (t : Nat) (A D : List Nat) (x z : Nat)
    (hJ : ∀ y ∈ A ++ [x], y ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      U (t + 1) ++ ((D ++ [z]) ++ V (t + 1))) :
    (x + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 ≤ z := by
  have hh := congrArg (fun w : List Nat => w.reverse[3]?) h
  dsimp only at hh
  rw [target_tail_index, raw_reverse t (A ++ [x]) hJ] at hh
  change (List.zipWith (· + ·) (lowRow t (A ++ [x])) (highRow t (A ++ [x])))[3]? = some z at hh
  obtain ⟨a, b, ha, _, hz⟩ := List.getElem?_zipWith_eq_some.mp hh
  rw [low_tail_index] at ha
  have hae : a = (x + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 := by
    exact (Option.some.inj ha).symm
  omega

private theorem odd_rightCarry (t : Nat) (ht : t % 2 = 1) : rightCarry t = 0 := by
  have hf : ∀ s : Fin 24, s.val % 2 = 1 → rightCarry s.val = 0 := by decide +kernel
  have hr := rightCarry_reduce t 0
  simp only [Nat.add_zero] at hr
  rw [hr]
  have htm : (t % 24) % 2 = 1 := by omega
  exact hf ⟨t % 24, Nat.mod_lt _ (by decide)⟩ htm

private theorem high_tail_index_odd (t : Nat) (A : List Nat) (x : Nat)
    (ht : t % 2 = 1) :
    (highRow t (A ++ [x]))[3]? = some (x % 10) := by
  have hg : growth t = 0 := by simp [growth, ht]
  unfold highRow
  rw [hg, List.drop_zero]
  rw [List.getElem?_append_right (by simp [norm_length, (background_sizes t).2])]
  simp [norm_length, (background_sizes t).2, norm_cons, odd_rightCarry t ht]

theorem odd_next_tail (t : Nat) (A D : List Nat) (x z : Nat)
    (ht : t % 2 = 1)
    (hJ : ∀ y ∈ A ++ [x], y ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      U (t + 1) ++ ((D ++ [z]) ++ V (t + 1))) :
    z = 2 * x + (norm 10 A (mwcU 10 (B t) (U t))).2 ∧
      x + (norm 10 A (mwcU 10 (B t) (U t))).2 < 10 := by
  have hc := tail_constraint t A (D ++ [z]) x hJ h
  have hmod0 : ¬ t % 6 = 0 := by omega
  have hmod24 : ¬ (t % 6 = 2 ∨ t % 6 = 4) := by omega
  simp only [tailAllowed, hmod0, hmod24, ↓reduceIte] at hc
  have hh := congrArg (fun w : List Nat => w.reverse[3]?) h
  dsimp only at hh
  rw [target_tail_index, raw_reverse t (A ++ [x]) hJ] at hh
  change (List.zipWith (· + ·) (lowRow t (A ++ [x])) (highRow t (A ++ [x])))[3]? = some z at hh
  rw [List.getElem?_zipWith, low_tail_index, high_tail_index_odd t A x ht] at hh
  simp only at hh
  have hh' := Option.some.inj hh
  have hx : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx] at hh'
  exact ⟨by omega, hc⟩

private theorem prefix_carry_le (t : Nat) (A : List Nat) (x : Nat)
    (hJ : ∀ y ∈ A ++ [x], y ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro y hy
    exact hJ y (by simp [hy])
  · exact (background_hyp t (A ++ [x]) hJ).cU_le

private theorem high_tail_index_even (t : Nat) (A : List Nat) (x y : Nat)
    (ht : t % 2 = 0) :
    (highRow t ((A ++ [y]) ++ [x]))[3]? =
      some ((y + (x + rightCarry t) / 10) % 10) := by
  have hg : growth t = 1 := by simp [growth, ht]
  unfold highRow
  rw [hg]
  rw [List.getElem?_append_right (by simp [norm_length, (background_sizes t).2])]
  simp [norm_length, (background_sizes t).2, norm_cons]

theorem even_next_tail (t : Nat) (A D : List Nat) (x y z : Nat)
    (ht : t % 2 = 0)
    (hJ : ∀ v ∈ (A ++ [y]) ++ [x], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) ((A ++ [y]) ++ [x]) (V t) (C t) =
      U (t + 1) ++ ((D ++ [z]) ++ V (t + 1))) :
    z = (x + (y + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10) % 10 +
      (y + (x + rightCarry t) / 10) % 10 := by
  have hh := congrArg (fun w : List Nat => w.reverse[3]?) h
  dsimp only at hh
  rw [target_tail_index, raw_reverse t ((A ++ [y]) ++ [x]) hJ] at hh
  change (List.zipWith (· + ·) (lowRow t ((A ++ [y]) ++ [x]))
    (highRow t ((A ++ [y]) ++ [x])))[3]? = some z at hh
  rw [List.getElem?_zipWith, low_tail_index, high_tail_index_even t A x y ht] at hh
  simp only at hh
  have he := (Option.some.inj hh).symm
  simpa only [norm_append, norm_cons, norm_nil] using he

/-- This is a local necessity, and does not force the whole terminal V block. -/
theorem phase0_penultimate (t : Nat) (A D : List Nat) (x y : Nat)
    (ht : t % 6 = 0)
    (hJ : ∀ v ∈ (A ++ [y]) ++ [x], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) ((A ++ [y]) ++ [x]) (V t) (C t) =
      U (t + 1) ++ ((D ++ [5]) ++ V (t + 1))) :
    y = 1 ∨ y = 10 := by
  have hx := tail_constraint t (A ++ [y]) (D ++ [5]) x hJ h
  simp only [tailAllowed, ht, ↓reduceIte] at hx
  have hh := even_next_tail t A D x y 5 (by omega) hJ h
  have hr : rightCarry t = 1 := by simp [rightCarry, ht]
  rw [hr] at hh
  have hy : y ≤ 18 := hJ y (by simp)
  have hA : ∀ v ∈ A, v ≤ 18 := by
    intro v hv
    exact hJ v (by simp [hv])
  have hc := norm_carry_le_one 10 (by decide) A (mwcU 10 (B t) (U t)) hA
    (background_hyp t ((A ++ [y]) ++ [x]) hJ).cU_le
  have hf : ∀ yy : Fin 19, ∀ cc : Fin 2,
      ((4 + (yy.val + cc.val) / 10) % 10 + (yy.val + (4 + 1) / 10) % 10 = 5 →
        yy.val = 1 ∨ yy.val = 10) ∧
      ((13 + (yy.val + cc.val) / 10) % 10 + (yy.val + (13 + 1) / 10) % 10 = 5 →
        yy.val = 1 ∨ yy.val = 10) := by decide +kernel
  have hf' := hf ⟨y, Nat.lt_succ_of_le hy⟩
    ⟨(norm 10 A (mwcU 10 (B t) (U t))).2, Nat.lt_succ_of_le hc⟩
  rcases hx with rfl | rfl
  · exact hf'.1 hh.symm
  · exact hf'.2 hh.symm

/-- Three consecutive complete splices pin two terminal coefficients. -/
theorem phase01_forced_tail (t : Nat) (A0 A1 A2 K3 : List Nat) (x0 x1 x2 : Nat)
    (ht : t % 6 = 0)
    (hb0 : ∀ y ∈ A0 ++ [x0], y ≤ 18)
    (hb1 : ∀ y ∈ A1 ++ [x1], y ≤ 18)
    (hb2 : ∀ y ∈ A2 ++ [x2], y ≤ 18)
    (h0 : mwNextJ 10 (B t) (U t) (A0 ++ [x0]) (V t) (C t) =
      U (t + 1) ++ ((A1 ++ [x1]) ++ V (t + 1)))
    (h1 : mwNextJ 10 (B (t + 1)) (U (t + 1)) (A1 ++ [x1]) (V (t + 1)) (C (t + 1)) =
      U (t + 2) ++ ((A2 ++ [x2]) ++ V (t + 2)))
    (h2 : mwNextJ 10 (B (t + 2)) (U (t + 2)) (A2 ++ [x2]) (V (t + 2)) (C (t + 2)) =
      U (t + 3) ++ (K3 ++ V (t + 3))) :
    x1 = 5 ∧ x2 = 10 := by
  have hc0 := prefix_carry_le t A0 x0 hb0
  have hc1 := prefix_carry_le (t + 1) A1 x1 hb1
  have hx0 := tail_constraint t A0 (A1 ++ [x1]) x0 hb0 h0
  simp only [tailAllowed, ht, ↓reduceIte] at hx0
  have hx1lo := next_tail_lower_bound t A0 A1 x0 x1 hb0 h0
  have ht1 : (t + 1) % 2 = 1 := by omega
  have hx2 := odd_next_tail (t + 1) A1 A2 x1 x2 ht1 hb1
    (by simpa only [Nat.add_assoc] using h1)
  have ht2 : (t + 2) % 6 = 2 := by omega
  have hx2c := tail_constraint (t + 2) A2 K3 x2 hb2
    (by simpa only [Nat.add_assoc] using h2)
  simp only [tailAllowed, ht2, Nat.reduceEqDiff, or_true, true_or, ↓reduceIte] at hx2c
  omega

#print axioms next_tail_lower_bound
#print axioms odd_next_tail
#print axioms even_next_tail
#print axioms phase0_penultimate
#print axioms phase01_forced_tail
end V3JunctionTail

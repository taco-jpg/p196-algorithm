import P196.Boundaries.V3Junctions.JunctionClosure.Step

/-! Exact boundary projections for the fixed decimal V3 junction.
No junction witness, search coverage, or global exclusion is asserted. -/
namespace V3JunctionTail
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def rightCarry (t : Nat) : Nat := [1, 0, 1, 0, 0, 0].getD (t % 6) 0

theorem rightCarry_reduce (t d : Nat) :
    rightCarry (t + d) = rightCarry (t % 24 + d) := by
  have h : (t + d) % 6 = (t % 24 + d) % 6 := by omega
  simp only [rightCarry, h]

theorem background_sizes (t : Nat) :
    (U t).length = 20 ∧ (V t).length = 3 := by
  have hf : ∀ s : Fin 24, (U s.val).length = 20 ∧ (V s.val).length = 3 := by
    decide +kernel
  have h := background_reduce t 0
  simp only [Nat.add_zero] at h
  rw [h.2.1, h.2.2.1]
  exact hf ⟨t % 24, Nat.mod_lt _ (by decide)⟩

theorem rightCarry_le (t : Nat) : rightCarry t ≤ 1 := by
  have hf : ∀ s : Fin 24, rightCarry s.val ≤ 1 := by decide +kernel
  have h := rightCarry_reduce t 0
  simp only [Nat.add_zero] at h
  rw [h]
  exact hf ⟨t % 24, Nat.mod_lt _ (by decide)⟩

theorem right_carry (t : Nat) (J : List Nat) (hJ : ∀ x ∈ J, x ≤ 18) :
    mwcVb 10 (B t) (U t) J (V t) (C t) = rightCarry t := by
  have hf : ∀ s : Fin 24, ∀ e : Fin 2,
      (norm 10 (V s.val).reverse
        (norm 10 (C s.val) (norm 10 (V s.val) e.val).2).2).2 = rightCarry s.val := by
    decide +kernel
  have hb := background_reduce t 0
  have hr := rightCarry_reduce t 0
  simp only [Nat.add_zero] at hb hr
  have he := (background_hyp t J hJ).eJ_le
  unfold mwcVb mweC mwcV
  rw [hb.2.2.1, hb.2.2.2.1, hr]
  exact hf ⟨t % 24, Nat.mod_lt _ (by decide)⟩
    ⟨mweJ 10 (B t) (U t) J, Nat.lt_succ_of_le he⟩

theorem raw_reverse (t : Nat) (J : List Nat) (hJ : ∀ x ∈ J, x ≤ 18) :
    (mwNextJ 10 (B t) (U t) J (V t) (C t)).reverse =
      List.zipWith (· + ·)
        ((norm 10 (V t) (mweJ 10 (B t) (U t) J)).1.reverse ++
          ((norm 10 J (mwcU 10 (B t) (U t))).1.reverse ++
            (mwYU 10 (B t) (U t)).reverse))
        ((norm 10 (V t).reverse (rightCarry t)).1.drop (growth t) ++
          ((norm 10 J.reverse (rightCarry t)).1 ++
            (mwXUb1 10 (B t) (U t) J (V t) (C t) ++
              (mwYUb 10 (B t) (U t) J (V t) (C t)).take (growth t)))) := by
  have hg := (nonjunction_checks t J hJ).1
  have hr := right_carry t J hJ
  have hs := background_sizes t
  have hgl : growth t ≤ 1 := by unfold growth; omega
  unfold mwNextJ
  simp only [hg]
  rw [List.reverse_zipWith]
  · simp only [List.reverse_append, List.reverse_reverse, mwMlo, mwMhi,
      mwDJ, mwXV1, mwDJb, mwYVb, hr, List.append_assoc]
  · simp only [List.length_append, List.length_reverse, List.length_take,
      List.length_drop, length_mwYU, length_mwYUb, length_mwYVb,
      length_mwMlo, length_mwMhi, hs.1, hs.2]
    omega

theorem splice_length (t : Nat) (J K : List Nat)
    (hJ : ∀ x ∈ J, x ≤ 18)
    (h : mwNextJ 10 (B t) (U t) J (V t) (C t) = U (t + 1) ++ (K ++ V (t + 1))) :
    K.length = J.length := by
  have hr := raw_reverse t J hJ
  have hs := background_sizes t
  have hs1 := background_sizes (t + 1)
  have hgl : growth t ≤ 1 := by unfold growth; omega
  have hl := congrArg List.length hr
  simp only [List.length_reverse, List.length_zipWith, List.length_append,
    List.length_drop, List.length_take, norm_length, length_mwYU,
    mwXUb1, length_mwYUb, hs.1, hs.2] at hl
  have hh := congrArg List.length h
  simp only [List.length_append, hs1.1, hs1.2] at hh
  omega

def portSuffix (t x c : Nat) : List Nat :=
  List.zipWith (· + ·)
    (norm 10 (V t) ((x + c) / 10)).1.reverse
    (((norm 10 (V t).reverse (rightCarry t)).1.drop (growth t) ++
      [(x + rightCarry t) % 10]).take 3)

theorem raw_suffix (t : Nat) (A : List Nat) (x : Nat)
    (hJ : ∀ y ∈ A ++ [x], y ≤ 18) :
    (mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t)).reverse.take 3 =
      portSuffix t x (norm 10 A (mwcU 10 (B t) (U t))).2 := by
  rw [raw_reverse t (A ++ [x]) hJ, List.take_zipWith]
  have hs := background_sizes t
  have hgl : growth t ≤ 1 := by unfold growth; omega
  have hout : mweJ 10 (B t) (U t) (A ++ [x]) =
      (x + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 := by
    simp [mweJ, norm_append, norm_cons]
  rw [hout, List.take_left' (by simp [norm_length, hs.2])]
  unfold portSuffix
  congr 1
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, norm_cons]
  have hpre : 3 ≤ ((norm 10 (V t).reverse (rightCarry t)).1.drop (growth t) ++
      [(x + rightCarry t) % 10]).length := by
    simp only [List.length_append, List.length_drop, norm_length,
      List.length_reverse, List.length_singleton, hs.2]
    omega
  simpa only [List.append_assoc, List.singleton_append, List.cons_append] using
    (List.take_append_of_le_length (l₁ :=
      (norm 10 (V t).reverse (rightCarry t)).1.drop (growth t) ++
        [(x + rightCarry t) % 10])
      (l₂ := (norm 10 A.reverse ((x + rightCarry t) / 10)).1 ++
        (mwXUb1 10 (B t) (U t) (A ++ [x]) (V t) (C t) ++
          (mwYUb 10 (B t) (U t) (A ++ [x]) (V t) (C t)).take (growth t))) hpre)

def tailAllowed (t x c : Nat) : Prop :=
  if t % 6 = 0 then x = 4 ∨ x = 13
  else if t % 6 = 2 ∨ t % 6 = 4 then x = 1 ∨ x = 10
  else x + c < 10

instance (t x c : Nat) : Decidable (tailAllowed t x c) := by
  unfold tailAllowed
  infer_instance

theorem suffix_arithmetic_fin : ∀ t : Fin 24, ∀ x : Fin 19, ∀ c : Fin 2,
    portSuffix t.val x.val c.val = (V (t.val + 1)).reverse ↔
      tailAllowed t.val x.val c.val := by
  decide +kernel

theorem suffix_arithmetic (t x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    portSuffix t x c = (V (t + 1)).reverse ↔ tailAllowed t x c := by
  have hb0 := background_reduce t 0
  have hr := rightCarry_reduce t 0
  simp only [Nat.add_zero] at hb0 hr
  have hb1 := background_reduce t 1
  have hm : t % 6 = (t % 24) % 6 := by omega
  unfold portSuffix tailAllowed
  rw [hb0.2.2.1, hb0.2.2.2.2.1, hb1.2.2.1, hr, hm]
  exact suffix_arithmetic_fin ⟨t % 24, Nat.mod_lt _ (by decide)⟩
    ⟨x, Nat.lt_succ_of_le hx⟩ ⟨c, Nat.lt_succ_of_le hc⟩

theorem tail_constraint (t : Nat) (A K : List Nat) (x : Nat)
    (hJ : ∀ y ∈ A ++ [x], y ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    tailAllowed t x (norm 10 A (mwcU 10 (B t) (U t))).2 := by
  have hh := congrArg (fun w : List Nat => w.reverse.take 3) h
  dsimp only at hh
  rw [raw_suffix t A x hJ] at hh
  simp only [List.reverse_append, List.append_assoc] at hh
  rw [List.take_left' (by simp [(background_sizes (t + 1)).2])] at hh
  have hx : x ≤ 18 := hJ x (by simp)
  have hA : ∀ y ∈ A, y ≤ 18 := by
    intro y hy
    exact hJ y (by simp [hy])
  have hc : (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t (A ++ [x]) hJ).cU_le
  exact (suffix_arithmetic t x _ hx hc).1 hh

#print axioms right_carry
#print axioms raw_reverse
#print axioms splice_length
#print axioms raw_suffix
#print axioms suffix_arithmetic
#print axioms tail_constraint
#print axioms rightCarry_reduce
#print axioms background_sizes
#print axioms rightCarry_le
#print axioms suffix_arithmetic_fin
end V3JunctionTail

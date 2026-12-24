import P196.Periodic.AffineReturns.AffineRuns.Conservation

/-! The full weighted permutation obstruction, without graph powers. -/

namespace PaperAffineRuns

open MovingCorridorFlux (prefixSum)

def EveryRowPresent (r : Nat) (A : Nat → Nat → Int) : Prop :=
  ∀ i, i < r → ∃ j, j < r ∧ A i j ≠ 0

def PermutationMatrix (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int) : Prop :=
  ∃ σ : Fin r → Fin r,
    (∀ i j, σ i = σ j → i = j) ∧
    (∀ j, ∃ i, σ i = j) ∧
    (∀ i j, A i.val j.val = if j = σ i then 1 else 0) ∧
    (∀ i, w i.val = w (σ i).val)

theorem conserved_row_mass (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (hc : Conserves r w A) :
    dot r w (fun i => prefixSum (A i) r) = prefixSum w r := by
  unfold dot
  calc
    _ = prefixSum (fun i => prefixSum (fun j => w i * A i j) r) r := by
      apply sum_congr
      intro i hi
      exact (sum_mul_left _ _ _).symm
    _ = prefixSum (fun j => prefixSum (fun i => w i * A i j) r) r :=
      sum_swap _ r r
    _ = _ := by
      apply sum_congr
      intro j hj
      exact hc j hj

theorem row_sum_positive (r : Nat) (A : Nat → Nat → Int)
    (hn : Nonnegative r A) (hr : EveryRowPresent r A) (i : Nat) (hi : i < r) :
    1 ≤ prefixSum (A i) r := by
  obtain ⟨j,hj,hne⟩ := hr i hi
  have hp := hn i hi j hj
  have hb := term_le_sum (A i) r j hj (hn i hi)
  omega

/-- Weighted conservation and a nonzero entry in every row force every
integer row sum to equal one. This excludes all row branching at once. -/
theorem unit_row_sums (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (hw : ∀ i, i < r → 0 < w i) (hn : Nonnegative r A)
    (hc : Conserves r w A) (hr : EveryRowPresent r A) :
    ∀ i, i < r → prefixSum (A i) r = 1 := by
  let f : Nat → Int := fun i => w i * (prefixSum (A i) r - 1)
  have hf : ∀ i, i < r → 0 ≤ f i := by
    intro i hi
    have hp := row_sum_positive r A hn hr i hi
    exact Int.mul_nonneg (Int.le_of_lt (hw i hi)) (by omega)
  have hs : prefixSum f r = 0 := by
    change prefixSum (fun i => w i * (prefixSum (A i) r - 1)) r = 0
    simp only [Int.mul_sub, Int.mul_one]
    rw [sum_sub]
    change dot r w (fun i => prefixSum (A i) r) - prefixSum w r = 0
    rw [conserved_row_mass r w A hc]
    omega
  intro i hi
  have hp := row_sum_positive r A hn hr i hi
  have ht := term_le_sum f r i hi hf
  rw [hs] at ht
  by_cases he : prefixSum (A i) r = 1
  · exact he
  · have hg : 0 < prefixSum (A i) r - 1 := by omega
    have hm := Int.mul_pos (hw i hi) hg
    change w i * (prefixSum (A i) r - 1) ≤ 0 at ht
    omega

theorem conserved_columns_present (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (hw : ∀ i, i < r → 0 < w i) (hc : Conserves r w A) (j : Nat) (hj : j < r) :
    ∃ i, i < r ∧ A i j ≠ 0 := by
  apply Classical.byContradiction
  intro hnone
  have hz : ∀ i, i < r → A i j = 0 := by
    intro i hi
    by_cases he : A i j = 0
    · exact he
    · exact False.elim (hnone ⟨i,hi,he⟩)
  have hs : dot r w (fun i => A i j) = 0 := by
    apply sum_zero
    intro i hi
    simp [hz i hi]
  have hh := hc j hj
  have hp := hw j hj
  omega

theorem all_one_of_total (f : Nat → Int) (r : Nat)
    (hp : ∀ i, i < r → 1 ≤ f i) (hs : prefixSum f r = (r : Int)) :
    ∀ i, i < r → f i = 1 := by
  have hn : ∀ i, i < r → 0 ≤ f i - 1 := by
    intro i hi
    have h := hp i hi
    omega
  have hz : prefixSum (fun i => f i - 1) r = 0 := by
    rw [sum_sub, hs, sum_const]
    simp
  intro i hi
  have ht := term_le_sum (fun i => f i - 1) r i hi hn
  rw [hz] at ht
  have hh := hp i hi
  dsimp only at ht
  omega

theorem unit_column_sums (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (hw : ∀ i, i < r → 0 < w i) (hn : Nonnegative r A)
    (hc : Conserves r w A) (hr : EveryRowPresent r A) :
    ∀ j, j < r → prefixSum (fun i => A i j) r = 1 := by
  apply all_one_of_total (fun j => prefixSum (fun i => A i j) r) r
  · intro j hj
    obtain ⟨i,hi,hne⟩ := conserved_columns_present r w A hw hc j hj
    have hp := hn i hi j hj
    have ht := term_le_sum (fun i => A i j) r i hi (fun i hi => hn i hi j hj)
    dsimp only at ht
    omega
  · rw [sum_swap]
    have hs := unit_row_sums r w A hw hn hc hr
    rw [sum_congr _ (fun _ => 1) r hs, sum_const]
    simp

theorem unit_sum_unique (f : Nat → Int) (r i j : Nat)
    (hn : ∀ k, k < r → 0 ≤ f k) (hs : prefixSum f r = 1)
    (hi : i < r) (hj : j < r) (he : f i = 1) (hf : f j = 1) : i = j := by
  obtain ⟨k,hk,hv,hrest⟩ := sum_eq_one f r hn hs
  have hik : i = k := by
    by_cases h : i = k
    · exact h
    · have hh := hrest i hi h
      omega
  have hjk : j = k := by
    by_cases h : j = k
    · exact h
    · have hh := hrest j hj h
      omega
  omega

/-- A genuine bijection of the finite coordinate set, with its entire
matrix and the weight of each matched coordinate, is constructed. -/
theorem present_rows_permutation (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (hw : ∀ i, i < r → 0 < w i) (hn : Nonnegative r A)
    (hc : Conserves r w A) (hr : EveryRowPresent r A) :
    PermutationMatrix r w A := by
  have hrow := unit_row_sums r w A hw hn hc hr
  have hcol := unit_column_sums r w A hw hn hc hr
  have hchoose : ∀ i : Fin r, ∃ j : Fin r,
      ∀ k : Fin r, A i.val k.val = if k = j then 1 else 0 := by
    intro i
    obtain ⟨j,hj,he,hrest⟩ := sum_eq_one (A i.val) r (hn i.val i.isLt)
      (hrow i.val i.isLt)
    refine ⟨⟨j,hj⟩,?_⟩
    intro k
    by_cases hk : k = ⟨j,hj⟩
    · subst k; simpa using he
    · have hne : k.val ≠ j := by
        intro e
        exact hk (Fin.ext e)
      simpa only [if_neg hk] using hrest k.val k.isLt hne
  let σ : Fin r → Fin r := fun i => Classical.choose (hchoose i)
  have hσ (i k : Fin r) : A i.val k.val = if k = σ i then 1 else 0 :=
    Classical.choose_spec (hchoose i) k
  have hinj : ∀ i j, σ i = σ j → i = j := by
    intro i j hij
    apply Fin.ext
    apply unit_sum_unique (fun k => A k (σ i).val) r i.val j.val
      (fun k hk => hn k hk (σ i).val (σ i).isLt)
      (hcol (σ i).val (σ i).isLt) i.isLt j.isLt
    · simpa using hσ i (σ i)
    · simpa only [hij, if_pos rfl] using hσ j (σ i)
  have hsurj : ∀ j, ∃ i, σ i = j := by
    intro j
    obtain ⟨i,hi,he,hrest⟩ := sum_eq_one (fun i => A i j.val) r
      (fun i hi => hn i hi j.val j.isLt) (hcol j.val j.isLt)
    refine ⟨⟨i,hi⟩,?_⟩
    have hh := hσ ⟨i,hi⟩ j
    by_cases hj : j = σ ⟨i,hi⟩
    · exact hj.symm
    · simp only [if_neg hj] at hh
      omega
  refine ⟨σ,hinj,hsurj,hσ,?_⟩
  intro i
  have hs : dot r w (fun k => A k (σ i).val) = w i.val := by
    unfold dot
    rw [sum_congr _ (fun k => if k = i.val then w i.val else 0) r
      (by
        intro k hk
        have hh := hσ ⟨k,hk⟩ (σ i)
        by_cases hki : k = i.val
        · have hf : (⟨k,hk⟩ : Fin r) = i := Fin.ext hki
          rw [hf] at hh
          simp only [↓reduceIte] at hh
          simp [hh, hki]
        · have hne : σ i ≠ σ ⟨k,hk⟩ := by
            intro e
            have hfin := hinj i ⟨k,hk⟩ e
            have hv := congrArg Fin.val hfin
            exact hki hv.symm
          simp only [if_neg hne] at hh
          simp only [hh, Int.mul_zero, if_neg hki]), sum_single, if_pos i.isLt]
  exact hs.symm.trans (hc (σ i).val (σ i).isLt)

end PaperAffineRuns

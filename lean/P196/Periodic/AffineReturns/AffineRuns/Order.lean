import P196.Periodic.AffineReturns.AffineRuns.Returns

/-! The order-preserving case of REPORT_205 C is a translation. -/

namespace PaperAffineRuns

theorem increasing_finite_identity {r : Nat} (σ : Fin r → Fin r)
    (hm : ∀ i j, i.val < j.val → (σ i).val < (σ j).val) :
    ∀ i, σ i = i := by
  have hlo : ∀ k (hk : k < r), k ≤ (σ ⟨k,hk⟩).val := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hstep := hm ⟨k,by omega⟩ ⟨k+1,hk⟩ (by simp)
      omega
  intro i
  have hdist : ∀ d (hd : i.val + d < r),
      (σ i).val + d ≤ (σ ⟨i.val+d,hd⟩).val := by
    intro d
    induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd
      have hp := ih (by omega)
      have hs := hm ⟨i.val+d,by omega⟩ ⟨i.val+(d+1),hd⟩ (by simp)
      omega
  have hi := i.isLt
  have hl := hlo i.val i.isLt
  change i.val ≤ (σ i).val at hl
  have hd := hdist (r-1-i.val) (by omega)
  have hh := (σ ⟨i.val + (r-1-i.val), by omega⟩).isLt
  apply Fin.ext
  omega

def OrderPreserving (r : Nat) (A : Nat → Nat → Int) : Prop :=
  ∀ i j k l, i < r → j < r → k < r → l < r →
    i < j → A i k = 1 → A j l = 1 → k < l

/-- The complete matrix, not merely its row sums, is the identity when
the surviving independent intervals preserve their spatial order. -/
theorem permutation_ordered_identity {r : Nat} {w : Nat → Int}
    {A : Nat → Nat → Int} (hp : PermutationMatrix r w A)
    (ho : OrderPreserving r A) :
    ∀ i, i < r → ∀ j, j < r → A i j = if j = i then 1 else 0 := by
  obtain ⟨σ,hi,hs,hA,hw⟩ := hp
  have he := increasing_finite_identity σ (by
    intro i j hij
    apply ho i.val j.val (σ i).val (σ j).val i.isLt j.isLt
      (σ i).isLt (σ j).isLt hij
    · simpa using hA i (σ i)
    · simpa using hA j (σ j))
  intro i hi j hj
  have hh := hA ⟨i,hi⟩ ⟨j,hj⟩
  rw [he] at hh
  simpa only [Fin.mk.injEq] using hh

theorem permutation_ordered_translation {r : Nat} {w : Nat → Int}
    {A : Nat → Nat → Int} (hp : PermutationMatrix r w A)
    (ho : OrderPreserving r A) (b x : Nat → Int) (i : Nat) (hi : i < r) :
    affine r A b x i = x i + b i := by
  have hA := permutation_ordered_identity hp ho i hi
  have hd : dot r (A i) x = x i := by
    unfold dot
    rw [sum_congr _ (fun j => if j = i then x i else 0) r
      (by
        intro j hj
        rw [hA j hj]
        by_cases he : j = i <;> simp [he]), sum_single, if_pos hi]
  simp [affine, hd]

theorem UniformReturn.ordered_unbounded_translation
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hu : AllUnbounded r (affineOrbit r A b x)) (ho : OrderPreserving r A) :
    (∀ i, i < r → ∀ j, j < r → A i j = if j = i then 1 else 0) ∧
      ∀ y i, i < r → affine r A b y i = y i + b i := by
  have hp := h.unbounded_iterations_permutation x hu
  exact ⟨permutation_ordered_identity hp ho,
    fun y i hi => permutation_ordered_translation hp ho b y i hi⟩

#print axioms ordinary_width_bounds
#print axioms UniformReturn.width_difference
#print axioms UniformReturn.nonnegative
#print axioms UniformReturn.conservation
#print axioms UniformReturn.drift_bound
#print axioms UniformReturn.matrix_constraints
#print axioms UniformReturn.mirrored_column_basis
#print axioms present_rows_permutation
#print axioms UniformReturn.unbounded_iterations_permutation
#print axioms UniformReturn.diagonal_unbounded_permutation
#print axioms UniformReturn.numeric_iterations
#print axioms UniformReturn.ordinary_unbounded_returns
#print axioms permutation_ordered_identity
#print axioms permutation_ordered_translation
#print axioms UniformReturn.ordered_unbounded_translation

end PaperAffineRuns

import P196.DigitCarry.Flux.MovingCorridorFlux.Core
import P196.DigitCarry.AffineLengths.AffineArithmetic

/-! Finite integer matrix arithmetic for independent run parameters. -/

namespace PaperAffineRuns

open MovingCorridorFlux (prefixSum)

theorem sum_congr (f g : Nat → Int) (r : Nat)
    (h : ∀ i, i < r → f i = g i) : prefixSum f r = prefixSum g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prefixSum]
    rw [ih (fun i hi => h i (by omega)), h r (by omega)]

theorem sum_const (c : Int) (r : Nat) :
    prefixSum (fun _ => c) r = (r : Int) * c := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih => simp [prefixSum, ih, Int.add_mul]

theorem sum_add (f g : Nat → Int) (r : Nat) :
    prefixSum (fun i => f i + g i) r = prefixSum f r + prefixSum g r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [prefixSum, ih]; omega

theorem sum_sub (f g : Nat → Int) (r : Nat) :
    prefixSum (fun i => f i - g i) r = prefixSum f r - prefixSum g r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [prefixSum, ih]; omega

theorem sum_mul_left (c : Int) (f : Nat → Int) (r : Nat) :
    prefixSum (fun i => c * f i) r = c * prefixSum f r := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih => simp [prefixSum, ih, Int.mul_add]

theorem sum_mul_right (f : Nat → Int) (c : Int) (r : Nat) :
    prefixSum (fun i => f i * c) r = prefixSum f r * c := by
  simpa only [Int.mul_comm] using sum_mul_left c f r

theorem sum_swap (f : Nat → Nat → Int) (r s : Nat) :
    prefixSum (fun i => prefixSum (f i) s) r =
      prefixSum (fun j => prefixSum (fun i => f i j) r) s := by
  induction r with
  | zero => simp [prefixSum, sum_const]
  | succ r ih =>
    simp only [prefixSum]
    rw [ih, ← sum_add]

theorem sum_nonneg (f : Nat → Int) (r : Nat)
    (h : ∀ i, i < r → 0 ≤ f i) : 0 ≤ prefixSum f r := by
  induction r with
  | zero => exact Int.le_refl 0
  | succ r ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hl := h r (by omega)
    simp only [prefixSum]
    omega

theorem sum_mono (f g : Nat → Int) (r : Nat)
    (h : ∀ i, i < r → f i ≤ g i) : prefixSum f r ≤ prefixSum g r := by
  have hn := sum_nonneg (fun i => g i - f i) r (fun i hi => by
    have hh := h i hi
    dsimp
    omega)
  rw [sum_sub] at hn
  omega

theorem term_le_sum (f : Nat → Int) (r j : Nat) (hj : j < r)
    (h : ∀ i, i < r → 0 ≤ f i) : f j ≤ prefixSum f r := by
  induction r with
  | zero => omega
  | succ r ih =>
    have ht := sum_nonneg f r (fun i hi => h i (by omega))
    have hl := h r (by omega)
    simp only [prefixSum]
    by_cases he : j = r
    · subst j; omega
    · have hb := ih (by omega) (fun i hi => h i (by omega))
      omega

theorem sum_zero (f : Nat → Int) (r : Nat)
    (h : ∀ i, i < r → f i = 0) : prefixSum f r = 0 := by
  rw [sum_congr f (fun _ => 0) r h, sum_const]
  simp

theorem sum_single (r j : Nat) (c : Int) :
    prefixSum (fun i => if i = j then c else 0) r =
      if j < r then c else 0 := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    simp only [prefixSum, ih]
    by_cases h : r = j
    · subst r; simp
    · by_cases hj : j < r
      · have hjs : j < r + 1 := by omega
        simp [h, hj, hjs]
      · have hjs : ¬ j < r + 1 := by omega
        simp [h, hj, hjs]

theorem sum_eq_one (f : Nat → Int) (r : Nat)
    (hn : ∀ i, i < r → 0 ≤ f i) (he : prefixSum f r = 1) :
    ∃ j, j < r ∧ f j = 1 ∧ ∀ i, i < r → i ≠ j → f i = 0 := by
  induction r with
  | zero => simp [prefixSum] at he
  | succ r ih =>
    have ht := sum_nonneg f r (fun i hi => hn i (by omega))
    have hl := hn r (by omega)
    simp only [prefixSum] at he
    by_cases hz : f r = 0
    · obtain ⟨j,hj,hf,hrest⟩ := ih (fun i hi => hn i (by omega)) (by omega)
      refine ⟨j, by omega, hf, ?_⟩
      intro i hi hij
      by_cases hir : i = r
      · subst i; exact hz
      · exact hrest i (by omega) hij
    · refine ⟨r, by omega, by omega, ?_⟩
      intro i hi hir
      have hb := term_le_sum f r i (by omega) (fun j hj => hn j (by omega))
      have hp := hn i hi
      omega

def dot (r : Nat) (w x : Nat → Int) : Int :=
  prefixSum (fun i => w i * x i) r

def affine (r : Nat) (A : Nat → Nat → Int) (b x : Nat → Int) (i : Nat) : Int :=
  dot r (A i) x + b i

def Orthant (r : Nat) (N x : Nat → Int) : Prop := ∀ i, i < r → N i ≤ x i

def bump (x : Nat → Int) (j k : Nat) (i : Nat) : Int :=
  x i + if i = j then (k : Int) else 0

theorem bump_orthant (r : Nat) (N : Nat → Int) (j k : Nat) :
    Orthant r N (bump N j k) := by
  intro i hi
  unfold bump
  split <;> omega

theorem dot_bump (r : Nat) (w x : Nat → Int) (j k : Nat) (hj : j < r) :
    dot r w (bump x j k) = dot r w x + w j * (k : Int) := by
  unfold dot bump
  simp only [Int.mul_add]
  rw [sum_add]
  have h : prefixSum (fun i => w i * if i = j then (k : Int) else 0) r =
      w j * (k : Int) := by
    rw [sum_congr _ (fun i => if i = j then w j * (k : Int) else 0) r
      (by intro i hi; split <;> simp_all), sum_single, if_pos hj]
  rw [h]

theorem affine_bump (r : Nat) (A : Nat → Nat → Int) (b x : Nat → Int)
    (i j k : Nat) (hj : j < r) :
    affine r A b (bump x j k) i = affine r A b x i + A i j * (k : Int) := by
  simp only [affine, dot_bump r (A i) x j k hj]
  omega

theorem dot_affine (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int)
    (b x : Nat → Int) :
    dot r w (affine r A b x) =
      dot r (fun j => dot r w (fun i => A i j)) x + dot r w b := by
  unfold dot affine
  simp only [Int.mul_add]
  rw [sum_add]
  congr 1
  calc
    _ = prefixSum (fun i => prefixSum (fun j => w i * (A i j * x j)) r) r := by
      apply sum_congr
      intro i hi
      exact (sum_mul_left _ _ _).symm
    _ = prefixSum (fun j => prefixSum (fun i => w i * (A i j * x j)) r) r :=
      sum_swap _ r r
    _ = _ := by
      apply sum_congr
      intro j hj
      simp only [← Int.mul_assoc, sum_mul_right]

theorem slope_nonneg (s c : Int) (h : ∀ k : Nat, 0 ≤ s * (k : Int) + c) :
    0 ≤ s := by
  let f : Agent102.Affine := ⟨s,c⟩
  have he : 0 ≤ f.eval f.cutoff := h f.cutoff
  have hh := (Agent102.Affine.eval_nonneg_iff f f.cutoff (Nat.le_refl _)).mp he
  change 0 < s ∨ (s = 0 ∧ 0 ≤ c) at hh
  omega

theorem bounded_slope_zero (s c M : Int)
    (h : ∀ k : Nat, 0 ≤ s * (k : Int) + c ∧ s * (k : Int) + c ≤ M) :
    s = 0 := by
  have hp := slope_nonneg s c (fun k => (h k).1)
  have hn := slope_nonneg (-s) (M-c) (by
    intro k
    have hh := (h k).2
    simp only [Int.neg_mul]
    omega)
  omega

end PaperAffineRuns

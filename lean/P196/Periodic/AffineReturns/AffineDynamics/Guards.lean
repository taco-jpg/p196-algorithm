import P196.Periodic.AffineReturns.AffineRuns.Sums

/-!
Finite signed polyhedral guard arithmetic for an exact eventually affine
stride. The matrix-derived stride is supplied in the separate dynamics proof.
-/
namespace PaperAffineDynamics

open PaperAffineRuns

theorem stride_formula (f : Nat → Int) (u p : Nat) (d : Int)
    (hs : ∀ t, u ≤ t → f (t + p) = f t + d) (s n : Nat) :
    f (u + s + p * n) = f (u + s) + (n : Int) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hs _ (by omega), ih]
    simp [Int.add_mul, Int.add_assoc]

theorem scalar_finite_guard_iff (f : Nat → Int) (u p : Nat) (hp : 0 < p)
    (d h : Int) (hs : ∀ t, u ≤ t → f (t + p) = f t + d) :
    (∀ t, h ≤ f t) ↔ (∀ t, t < u + p → h ≤ f t) ∧ 0 ≤ d := by
  constructor
  · intro hall
    refine ⟨fun t _ => hall t,?_⟩
    apply slope_nonneg d (f u - h)
    intro n
    have hn := hall (u + 0 + p * n)
    rw [stride_formula f u p d hs 0 n] at hn
    simp only [Nat.add_zero] at hn
    rw [Int.mul_comm]
    omega
  · rintro ⟨hprefix,hd⟩ t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t < u + p
      · exact hprefix t ht
      · have hbefore : t - p < t := by omega
        have hstart : u ≤ t - p := by omega
        have he : t - p + p = t := by omega
        have hs' := hs (t - p) hstart
        rw [he] at hs'
        have hg := ih (t - p) hbefore
        omega

theorem dot_add (r : Nat) (w x y : Nat → Int) :
    dot r w (fun i => x i + y i) = dot r w x + dot r w y := by
  unfold dot
  simp only [Int.mul_add]
  exact sum_add _ _ r

theorem dot_congr (r : Nat) (w x y : Nat → Int)
    (he : ∀ i, i < r → x i = y i) : dot r w x = dot r w y := by
  apply sum_congr
  intro i hi
  rw [he i hi]

def Guard (r k : Nat) (G : Nat → Nat → Int) (h x : Nat → Int) : Prop :=
  ∀ j, j < k → h j ≤ dot r (G j) x

/-- Arbitrary signed rows and thresholds: one transient plus one period,
together with nonnegative drift in every guard row, is equivalent to the
guard at every future time. -/
theorem finite_guard_iff (r k u p : Nat) (hp : 0 < p)
    (G : Nat → Nat → Int) (h D : Nat → Int) (X : Nat → Nat → Int)
    (hs : ∀ t, u ≤ t → ∀ i, i < r → X (t + p) i = X t i + D i) :
    (∀ t, Guard r k G h (X t)) ↔
      (∀ t, t < u + p → Guard r k G h (X t)) ∧
      (∀ j, j < k → 0 ≤ dot r (G j) D) := by
  have hd (j : Nat) : ∀ t, u ≤ t →
      dot r (G j) (X (t + p)) = dot r (G j) (X t) + dot r (G j) D := by
    intro t ht
    rw [dot_congr r (G j) _ (fun i => X t i + D i) (hs t ht), dot_add]
  constructor
  · intro hall
    refine ⟨fun t _ => hall t,?_⟩
    intro j hj
    exact ((scalar_finite_guard_iff (fun t => dot r (G j) (X t)) u p hp
      (dot r (G j) D) (h j) (hd j)).1 (fun t => hall t j hj)).2
  · rintro ⟨hprefix,hdrift⟩ t j hj
    exact (scalar_finite_guard_iff (fun t => dot r (G j) (X t)) u p hp
      (dot r (G j) D) (h j) (hd j)).2
      ⟨fun t ht => hprefix t ht j hj,hdrift j hj⟩ t

end PaperAffineDynamics

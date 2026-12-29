import P196.TemporalCarry.Window

/-!
A compressed observation before a growing palindrome hit. A symmetric
decimal coefficient word over {0,11} is determined by its residue modulo
2^k as soon as 2k covers its width. Neither the equalities of complete
carry histories nor equality of the two initial seeds is assumed.
-/
namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-- A candidate for the full pair-sum word of a growing palindrome hit. -/
def Mask (q : Nat → Nat) (L : Nat) : Prop :=
  (∀ i, i < L → q i = 0 ∨ q i = 11) ∧
  (∀ i, i < L → q i = q (L-1-i))

/-- Keep the odd multiplier in the induction. Removing a decimal place
and a factor two multiplies this odd number by five. -/
private theorem prefix_scaled (k L a b c : Nat) (f g : Nat → Nat)
    (ha : a % 2 = 1)
    (hf : ∀ i, i < L → f i = 0 ∨ f i = 11)
    (hg : ∀ i, i < L → g i = 0 ∨ g i = 11)
    (he : a * value f L + 2^k*b = a * value g L + 2^k*c) :
    ∀ i, i < k → i < L → f i = g i := by
  induction k generalizing a L f g with
  | zero => intro i hi; omega
  | succ k ih =>
    cases L with
    | zero => intro i _ hi; omega
    | succ L =>
      let F := fun i => f (i+1)
      let G := fun i => g (i+1)
      rw [value_shift, value_shift, Nat.mul_add, Nat.mul_add a (g 0),
        Nat.mul_left_comm a 10, Nat.mul_left_comm a 10, Nat.pow_succ,
        Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k), Nat.mul_assoc 2 (2^k)] at he
      change a * f 0 + 10 * (a * value F L) + 2 * (2^k*b) =
        a * g 0 + 10 * (a * value G L) + 2 * (2^k*c) at he
      have h0 : f 0 = g 0 := by
        rcases hf 0 (by omega) with h | h <;>
          rcases hg 0 (by omega) with j | j <;> rw [h,j] at he ⊢ <;> omega
      rw [h0] at he
      have ht : (5*a) * value F L + 2^k*b = (5*a) * value G L + 2^k*c := by
        rw [Nat.mul_assoc, Nat.mul_assoc 5 a]
        omega
      intro i hi hL
      cases i with
      | zero => exact h0
      | succ i =>
        exact ih L (5*a) F G (by omega) (fun j hj => hf (j+1) (by omega))
          (fun j hj => hg (j+1) (by omega)) ht i (by omega) (by omega)

/-- No reflection is needed to recover any first k active coefficients. -/
theorem prefix_injective (k L : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i < L → f i = 0 ∨ f i = 11)
    (hg : ∀ i, i < L → g i = 0 ∨ g i = 11)
    (he : value f L % 2^k = value g L % 2^k) :
    ∀ i, i < k → i < L → f i = g i := by
  apply prefix_scaled k L 1 (value g L / 2^k) (value f L / 2^k) f g (by decide) hf hg
  have h1 := Nat.mod_add_div (value f L) (2^k)
  have h2 := Nat.mod_add_div (value g L) (2^k)
  omega

/-- A single residue determines all active cells of a symmetric mask. -/
theorem mask_injective (k L : Nat) (f g : Nat → Nat)
    (hw : L ≤ 2*k) (hf : Mask f L) (hg : Mask g L)
    (he : value f L % 2^k = value g L % 2^k) :
    ∀ i, i < L → f i = g i := by
  have hp := prefix_injective k L f g hf.1 hg.1 he
  intro i hi
  by_cases h : i < k
  · exact hp i h hi
  · rw [hf.2 i hi, hg.2 i hi]
    exact hp _ (by omega) (by omega)

/-- A k-bit state updated by the preceding N rows. This excludes the
terminal addition itself. -/
def key (k : Nat) (q : Nat → Nat) (L N : Nat) : Nat :=
  fold (2^k) (sample (2^k) q L) N

/-- Checks a proposed mask using only width and a k-bit observation. -/
def Fits (L k r : Nat) (f : Nat → Nat) : Prop :=
  Mask f L ∧ value f L % 2^k = (2^k - (99*r) % 2^k) % 2^k

theorem fits_unique (L k r : Nat) (f g : Nat → Nat) (hw : L ≤ 2*k)
    (hf : Fits L k r f) (hg : Fits L k r g) :
    ∀ i, i < L → f i = g i := by
  exact mask_injective k L f g hw hf.1 hg.1 (hf.2.trans hg.2.symm)

/-- The physical source of a growing hit must pass this mask check. -/
theorem growing_fits (n W L N k : Nat) (d e : Nat → Nat)
    (hc : Canonical n d W) (ht : Canonical (orbit n N) e L)
    (hN : 2*k+2 ≤ N) (ho : carry (columnSum e L) L = 1)
    (hp : Palindrome (orbit n (N+1))) :
    Fits L k (key k (columnSum d W) W N) (columnSum e L) := by
  have hv : orbit n (N+1) = value (columnSum e L) L :=
    step_eq_word_value _ _ _ _ ht (fun _ _ => rfl)
  have hh : Palindrome (step (value e L)) := by
    rw [ht.2.2.2]
    exact hp
  have hb := (step_palindrome_iff_overflow e L ht.1 ht.2.1 ht.2.2.1 ho).mp hh
  refine ⟨⟨hb.2,columnSum_symmetric e L⟩, ?_⟩
  rw [← hv]
  have hx := decode_mixed n d W N k 0 hc (Or.inl hN) (Or.inr rfl)
  simp only [Nat.pow_zero, Nat.mul_one] at hx
  exact hx

/-- Regardless of the initial widths and seeds, equality of one k-bit
state forces equality of both the full terminal mask and the hit value. -/
theorem growing_unique (n m W V L N P k : Nat) (d f e g : Nat → Nat)
    (hn : Canonical n d W) (hm : Canonical m f V)
    (he : Canonical (orbit n N) e L) (hg : Canonical (orbit m P) g L)
    (hN : 2*k+2 ≤ N) (hP : 2*k+2 ≤ P) (hw : L ≤ 2*k)
    (hoe : carry (columnSum e L) L = 1) (hog : carry (columnSum g L) L = 1)
    (hpe : Palindrome (orbit n (N+1))) (hpg : Palindrome (orbit m (P+1)))
    (heq : key k (columnSum d W) W N = key k (columnSum f V) V P) :
    (∀ i, i < L → columnSum e L i = columnSum g L i) ∧
      orbit n (N+1) = orbit m (P+1) := by
  have h1 := growing_fits n W L N k d e hn he hN hoe hpe
  have h2 := growing_fits m V L P k f g hm hg hP hog hpg
  rw [heq] at h1
  have hq := fits_unique _ _ _ _ _ hw h1 h2
  refine ⟨hq, ?_⟩
  exact (step_eq_word_value _ e _ _ he hq).trans
    (step_eq_word_value _ g _ _ hg (fun _ _ => rfl)).symm

end P196.TemporalCarry

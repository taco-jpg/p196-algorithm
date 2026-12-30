import P196.BulkCarryArithmetic.LinearCharges.Congruence

/-! Sparse, signed linear certificates. All finite certificate data are
interpreted as integer linear combinations of the stated source equations.
Normalization merges equal coordinates and removes zero coefficients.
Reduction modulo zero is exact; other reductions preserve congruence. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges

abbrev Terms := List (Nat × Int)

def evaluate : Terms → (Nat → Int) → Int
  | [], _ => 0
  | (i, c) :: ts, x => c * x i + evaluate ts x

def scale (c : Int) (ts : Terms) : Terms :=
  ts.map (fun term => (term.1, c * term.2))

def combine {α : Type} (cert : List (α × Int)) (row : α → Terms) : Terms :=
  cert.flatMap (fun term => scale term.2 (row term.1))

theorem evaluate_append (ts us : Terms) (x : Nat → Int) :
    evaluate (ts ++ us) x = evaluate ts x + evaluate us x := by
  induction ts with
  | nil => simp [evaluate]
  | cons term ts ih =>
    rcases term with ⟨i, c⟩
    simp only [List.cons_append, evaluate, ih]
    omega

theorem evaluate_scale (c : Int) (ts : Terms) (x : Nat → Int) :
    evaluate (scale c ts) x = c * evaluate ts x := by
  induction ts with
  | nil => simp [evaluate, scale]
  | cons term ts ih =>
    rcases term with ⟨i, d⟩
    simp only [scale, List.map_cons, evaluate] at *
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem evaluate_combine {α : Type} (cert : List (α × Int))
    (row : α → Terms) (x : Nat → Int) :
    evaluate (combine cert row) x =
      (cert.map (fun term => term.2 * evaluate (row term.1) x)).sum := by
  induction cert with
  | nil => rfl
  | cons term cert ih =>
    simp only [combine, List.flatMap_cons, evaluate_append, evaluate_scale,
      List.map_cons, List.sum_cons] at *
    rw [ih]

/-- Add one coordinate to an already sparse list. The function does not
require the input to be sorted, and also works on lists with repetitions. -/
def insertTerm (i : Nat) (c : Int) : Terms → Terms
  | [] => if c = 0 then [] else [(i, c)]
  | (j, d) :: ts =>
      if i = j then
        if c + d = 0 then ts else (j, c + d) :: ts
      else (j, d) :: insertTerm i c ts

def normalize : Terms → Terms
  | [] => []
  | (i, c) :: ts => insertTerm i c (normalize ts)

theorem evaluate_insertTerm (i : Nat) (c : Int) (ts : Terms) (x : Nat → Int) :
    evaluate (insertTerm i c ts) x = c * x i + evaluate ts x := by
  induction ts with
  | nil =>
    by_cases hc : c = 0
    · simp [insertTerm, hc, evaluate]
    · simp [insertTerm, hc, evaluate]
  | cons term ts ih =>
    rcases term with ⟨j, d⟩
    by_cases hij : i = j
    · subst j
      by_cases hcd : c + d = 0
      · have hz : c * x i + d * x i = 0 := by
          rw [← Int.add_mul, hcd, Int.zero_mul]
        simp only [insertTerm, if_pos rfl, hcd, if_true, evaluate]
        omega
      · simp only [insertTerm, if_pos rfl, hcd, if_false, if_true, evaluate, Int.add_mul]
        omega
    · simp only [insertTerm, hij, if_false, evaluate, ih]
      omega

theorem evaluate_normalize (ts : Terms) (x : Nat → Int) :
    evaluate (normalize ts) x = evaluate ts x := by
  induction ts with
  | nil => rfl
  | cons term ts ih =>
    rcases term with ⟨i, c⟩
    simp only [normalize, evaluate_insertTerm, evaluate, ih]

/-- Reduce every stored coefficient and omit zero residues. -/
def reduceMod (M : Int) : Terms → Terms
  | [] => []
  | (i, c) :: ts =>
      if c % M = 0 then reduceMod M ts
      else (i, c % M) :: reduceMod M ts

def normalizeMod (M : Int) (ts : Terms) : Terms :=
  reduceMod M (normalize ts)

theorem evaluate_reduceMod (M : Int) (ts : Terms) (x : Nat → Int) :
    Cong M (evaluate (reduceMod M ts) x) (evaluate ts x) := by
  induction ts with
  | nil => exact Cong.refl _ _
  | cons term ts ih =>
    rcases term with ⟨i, c⟩
    have hh := ((cong_mod M c).mul_right (x i)).add ih
    by_cases hc : c % M = 0
    · simpa only [reduceMod, hc, if_true, evaluate, Int.zero_mul, Int.zero_add] using hh
    · simpa only [reduceMod, hc, if_false, evaluate] using hh

theorem evaluate_normalizeMod (M : Int) (ts : Terms) (x : Nat → Int) :
    Cong M (evaluate (normalizeMod M ts) x) (evaluate ts x) := by
  unfold normalizeMod
  simpa only [evaluate_normalize] using evaluate_reduceMod M (normalize ts) x

theorem evaluate_normalizeMod_zero (ts : Terms) (x : Nat → Int) :
    evaluate (normalizeMod 0 ts) x = evaluate ts x := by
  have h := (cong_iff_emod 0 _ _).mp (evaluate_normalizeMod 0 ts x)
  simpa using h

theorem congruence_reduce {M N a b : Int} (hNM : N ∣ M) (h : Cong M a b) :
    Cong N a b := Int.dvd_trans hNM h

theorem combine_cong_zero {α : Type} (N : Int) (cert : List (α × Int))
    (row : α → Terms) (x : Nat → Int)
    (hrows : ∀ term ∈ cert, Cong N (evaluate (row term.1) x) 0) :
    Cong N (evaluate (combine cert row) x) 0 := by
  induction cert with
  | nil => exact Cong.refl _ _
  | cons term cert ih =>
    have ht := (hrows term (by simp)).mul_left term.2
    have hs := ih (fun e he => hrows e (by simp [he]))
    simpa only [combine, List.flatMap_cons, evaluate_append, evaluate_scale,
      Int.mul_zero, Int.zero_add] using ht.add hs

/-- A checked sparse certificate gives an annihilator of the target
coordinate. Exact certificates use M=0; modular certificates may be reduced
further to any divisor N of the normalization modulus. -/
theorem normalized_certificate_dvd {α : Type} (M N : Int)
    (cert : List (α × Int)) (row : α → Terms) (x : Nat → Int)
    (i : Nat) (r : Int) (hNM : N ∣ M)
    (hcert : normalizeMod M (combine cert row) = [(i, r)])
    (hrows : ∀ term ∈ cert, Cong N (evaluate (row term.1) x) 0) :
    N ∣ r * x i := by
  have hn := congruence_reduce hNM (evaluate_normalizeMod M (combine cert row) x)
  have hz := hn.trans (combine_cong_zero N cert row x hrows)
  rw [hcert] at hz
  simpa only [evaluate, Int.add_zero, Cong, Int.sub_zero] using hz

theorem normalized_certificate_dvd_exact_or_same {α : Type} (M N : Int)
    (cert : List (α × Int)) (row : α → Terms) (x : Nat → Int)
    (i : Nat) (r : Int) (hM : M = 0 ∨ N = M)
    (hcert : normalizeMod M (combine cert row) = [(i, r)])
    (hrows : ∀ term ∈ cert, Cong N (evaluate (row term.1) x) 0) :
    N ∣ r * x i := by
  apply normalized_certificate_dvd M N cert row x i r ?_ hcert hrows
  rcases hM with hM | hM
  · rw [hM]
    exact Int.dvd_zero N
  · rw [hM]
    exact Int.dvd_refl M

/-- Source equations modulo any multiple of four may be used in a
certificate normalized modulo four. -/
theorem normalized_certificate_mod4 {α : Type} (N : Int)
    (cert : List (α × Int)) (row : α → Terms) (x : Nat → Int)
    (i : Nat) (r : Int) (h4N : (4 : Int) ∣ N)
    (hcert : normalizeMod 4 (combine cert row) = [(i, r)])
    (hrows : ∀ term ∈ cert, Cong N (evaluate (row term.1) x) 0) :
    (4 : Int) ∣ r * x i := by
  exact normalized_certificate_dvd 4 4 cert row x i r (Int.dvd_refl 4) hcert
    (fun term ht => congruence_reduce h4N (hrows term ht))

end PaperSpatialWeightsMod198

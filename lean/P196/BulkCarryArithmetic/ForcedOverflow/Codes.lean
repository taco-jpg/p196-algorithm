import P196.BulkCarryArithmetic.ForcedOverflow.Basic

/-! Finite residue codes and the exact predicates stated in REPORT_214 Section 5.
The code bases are nine; temporal iteration is the existing generic `iter`. -/

namespace PaperForcedOverflow

open PaperAffineDynamics PaperPermutationReturns

abbrev State3 := Fin 729
abbrev State4 := Fin 6561

def d0 (x : Nat) : Nat := x % 9
def d1 (x : Nat) : Nat := x / 9 % 9
def d2 (x : Nat) : Nat := x / 81 % 9
def d3 (x : Nat) : Nat := x / 729 % 9

def code3 (a b c : Nat) : State3 :=
  ⟨a % 9 + 9 * (b % 9) + 81 * (c % 9), by omega⟩

def code4 (a b c d : Nat) : State4 :=
  ⟨a % 9 + 9 * (b % 9) + 81 * (c % 9) + 729 * (d % 9), by omega⟩

def next3 (x : State3) : State3 :=
  code3 (d0 x + d2 x) (d1 x + d0 x) (d2 x + d1 x)

def next4 (x : State4) : State4 :=
  code4 (d0 x + d3 x) (d1 x + d0 x) (d2 x + d1 x) (d3 x + d2 x)

def digits3 (x : State3) : List Nat := [d0 x, d1 x, d2 x]
def digits4 (x : State4) : List Nat := [d0 x, d1 x, d2 x, d3 x]
def lift3 (x : State3) : List Nat := [d0 x + d2 x, d1 x + d0 x, d2 x + d1 x]
def lift4 (x : State4) : List Nat := [d0 x + d3 x, d1 x + d0 x, d2 x + d1 x, d3 x + d2 x]

theorem code3_digits (a b c : Nat) :
    d0 (code3 a b c) = a % 9 ∧ d1 (code3 a b c) = b % 9 ∧ d2 (code3 a b c) = c % 9 := by
  simp only [d0, d1, d2, code3]
  omega

theorem code4_digits (a b c d : Nat) :
    d0 (code4 a b c d) = a % 9 ∧ d1 (code4 a b c d) = b % 9 ∧
      d2 (code4 a b c d) = c % 9 ∧ d3 (code4 a b c d) = d % 9 := by
  simp only [d0, d1, d2, d3, code4]
  omega

theorem code3_decode (x : State3) : code3 (d0 x) (d1 x) (d2 x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [code3, d0, d1, d2]
  omega

theorem code4_decode (x : State4) : code4 (d0 x) (d1 x) (d2 x) (d3 x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [code4, d0, d1, d2, d3]
  omega

def Safe3 (x : State3) : Prop := d0 x ≠ 0 ∧ d1 x ≠ 0 ∧ d2 x ≠ 0
def Safe4 (x : State4) : Prop := d0 x ≠ 0 ∧ d1 x ≠ 0 ∧ d2 x ≠ 0 ∧ d3 x ≠ 0
instance (x : State3) : Decidable (Safe3 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (x : State4) : Decidable (Safe4 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def total3 (x : State3) : Nat := (d0 x + d1 x + d2 x) % 9
def Class3 (x : State3) : Prop :=
  (total3 x = 0 ∧ Safe3 x) ∨
    ((total3 x = 3 ∨ total3 x = 6) ∧ d0 x % 3 ≠ 0 ∧ d1 x % 3 ≠ 0 ∧ d2 x % 3 ≠ 0)
instance (x : State3) : Decidable (Class3 x) := inferInstanceAs (Decidable (_ ∨ _))

def AlternatingZero (x : State4) : Prop := (d0 x + d2 x) % 9 = (d1 x + d3 x) % 9
instance (x : State4) : Decidable (AlternatingZero x) := inferInstanceAs (Decidable (_ = _))

def mean4 (x : State4) : Nat := (7 * (d0 x + d1 x + d2 x + d3 x)) % 9
def u4 (x : State4) : Nat := (d0 x + 9 - d2 x) % 9
def v4 (x : State4) : Nat := (d1 x + 9 - d3 x) % 9
def product4 (x : State4) : Nat :=
  (u4 x * v4 x * ((u4 x + 9 - v4 x) % 9) * ((u4 x + v4 x) % 9)) % 9
def PrimitiveDifference (x : State4) : Prop := u4 x % 3 ≠ 0 ∨ v4 x % 3 ≠ 0
instance (x : State4) : Decidable (PrimitiveDifference x) := inferInstanceAs (Decidable (_ ∨ _))

def Case41 (x : State4) : Prop := mean4 x % 3 ≠ 0 ∧ u4 x % 3 = 0 ∧ v4 x % 3 = 0
def Case42 (x : State4) : Prop := mean4 x = 0 ∧ PrimitiveDifference x ∧ product4 x ≠ 0
def Case43 (x : State4) : Prop := (mean4 x = 3 ∨ mean4 x = 6) ∧ PrimitiveDifference x ∧ product4 x = 0
def Case44 (x : State4) : Prop := (mean4 x = 3 ∨ mean4 x = 6) ∧ u4 x = 0 ∧ v4 x = 0
instance (x : State4) : Decidable (Case41 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (x : State4) : Decidable (Case42 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (x : State4) : Decidable (Case43 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (x : State4) : Decidable (Case44 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def Class4 (x : State4) : Prop :=
  AlternatingZero x ∧ (Case41 x ∨ Case42 x ∨ Case43 x ∨ Case44 x)
instance (x : State4) : Decidable (Class4 x) := inferInstanceAs (Decidable (_ ∧ _))

def Constant3 (x : State3) : Prop := d0 x = d1 x ∧ d1 x = d2 x
def Constant4 (x : State4) : Prop := d0 x = d1 x ∧ d1 x = d2 x ∧ d2 x = d3 x
instance (x : State3) : Decidable (Constant3 x) := inferInstanceAs (Decidable (_ ∧ _))
instance (x : State4) : Decidable (Constant4 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def rotate3 (x : State3) : State3 := code3 (d1 x) (d2 x) (d0 x)
def rotate4 (x : State4) : State4 := code4 (d1 x) (d2 x) (d3 x) (d0 x)
def Spatial3 (x : State3) : Prop := ∀ s : Fin 3, 0 < s.val → iter rotate3 x s.val ≠ x
def Spatial4 (x : State4) : Prop := ∀ s : Fin 4, 0 < s.val → iter rotate4 x s.val ≠ x
instance (x : State3) : Decidable (Spatial3 x) := inferInstanceAs (Decidable (∀ s : Fin 3, _))
instance (x : State4) : Decidable (Spatial4 x) := inferInstanceAs (Decidable (∀ s : Fin 4, _))

def period3 (x : State3) : Nat := if iter next3 x 2 = x then 2 else 6
def period4 (x : State4) : Nat :=
  if iter next4 x 2 = x then 2 else if iter next4 x 6 = x then 6 else 24

def MinimalCheck {r : Nat} (f : Fin r → Fin r) (x : Fin r) (p : Nat) : Prop :=
  0 < p ∧ iter f x p = x ∧ ∀ k : Fin p, 0 < k.val → iter f x k.val ≠ x
instance {r : Nat} (f : Fin r → Fin r) (x : Fin r) (p : Nat) : Decidable (MinimalCheck f x p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem minimalCheck_cycle {r : Nat} (f : Fin r → Fin r) (x : Fin r) (p : Nat)
    (h : MinimalCheck f x p) : CycleLength f x p :=
  ⟨h.1, h.2.1, fun k hk0 hkp => h.2.2 ⟨k, hkp⟩ hk0⟩

def Canon3 (x : State3) : Prop := ∀ t : Fin 18, x.val ≤ (iter next3 x t.val).val
def Canon4 (x : State4) : Prop := ∀ t : Fin 24, x.val ≤ (iter next4 x t.val).val
instance (x : State3) : Decidable (Canon3 x) := inferInstanceAs (Decidable (∀ t : Fin 18, _))
instance (x : State4) : Decidable (Canon4 x) := inferInstanceAs (Decidable (∀ t : Fin 24, _))

def join4 (d : Fin 9) (x : State3) : State4 := ⟨x.val + 729 * d.val, by have := x.isLt; have := d.isLt; omega⟩
def split4 (x : State4) : Fin 9 × State3 :=
  (⟨x.val / 729, by have := x.isLt; omega⟩, ⟨x.val % 729, Nat.mod_lt _ (by decide)⟩)

theorem join_split4 (x : State4) : join4 (split4 x).1 (split4 x).2 = x := by
  apply Fin.ext
  simp only [join4, split4]
  omega

theorem split_join4 (d : Fin 9) (x : State3) : split4 (join4 d x) = (d, x) := by
  have hx := x.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [split4, join4] <;> omega

def count3 (P : State3 → Bool) : Nat := ((List.finRange 729).filter P).length
def rowCount4 (P : State4 → Bool) (d : Fin 9) : Nat :=
  ((List.finRange 729).filter (fun x => P (join4 d x))).length
def count4 (P : State4 → Bool) : Nat := ((List.finRange 9).map (rowCount4 P)).sum

end PaperForcedOverflow

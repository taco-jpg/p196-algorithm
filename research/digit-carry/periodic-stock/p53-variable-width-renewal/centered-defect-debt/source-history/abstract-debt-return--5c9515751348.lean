import Std

/-!
# Abstract certificate lemmas for the persistent P53 reduction

These lemmas are deliberately conditional and do not redefine or replace the
original reverse-and-add operation.  The physical adapter, finite local
certificate coverage, and actual P53 root-return rank are separate obligations.
-/

namespace P196.PersistentP53Abstract

def pathEnd {α : Type} (a : α) : List α → α
  | [] => a
  | b :: rest => pathEnd b rest

def pathWeight {α : Type} (w : α → α → Int) (a : α) : List α → Int
  | [] => 0
  | b :: rest => w a b + pathWeight w b rest

def pathOK {α : Type} (E : α → α → Prop) (a : α) : List α → Prop
  | [] => True
  | b :: rest => E a b ∧ pathOK E b rest

theorem pathWeight_le_potential {α : Type}
    (E : α → α → Prop) (w : α → α → Int) (pot : α → Int)
    (h : ∀ a b, E a b → w a b ≤ pot b - pot a)
    (a : α) (xs : List α) (ok : pathOK E a xs) :
    pathWeight w a xs ≤ pot (pathEnd a xs) - pot a := by
  induction xs generalizing a with
  | nil =>
    simp [pathWeight, pathEnd]
  | cons b rest ih =>
    change E a b ∧ pathOK E b rest at ok
    simp only [pathWeight, pathEnd]
    have h₁ := h a b ok.1
    have h₂ := ih b ok.2
    omega

theorem tight_path_of_potential_equality {α : Type}
    (E : α → α → Prop) (w : α → α → Int) (pot : α → Int)
    (h : ∀ a b, E a b → w a b ≤ pot b - pot a)
    (a : α) (xs : List α) (ok : pathOK E a xs)
    (eqw : pathWeight w a xs = pot (pathEnd a xs) - pot a) :
    pathOK (fun x y => E x y ∧ w x y = pot y - pot x) a xs := by
  induction xs generalizing a with
  | nil =>
    trivial
  | cons b rest ih =>
    change E a b ∧ pathOK E b rest at ok
    change (E a b ∧ w a b = pot b - pot a) ∧
      pathOK (fun x y => E x y ∧ w x y = pot y - pot x) b rest
    simp only [pathWeight, pathEnd] at eqw
    have h₁ := h a b ok.1
    have h₂ := pathWeight_le_potential E w pot h b rest ok.2
    have h₃ : w a b = pot b - pot a := by omega
    have h₄ : pathWeight w b rest = pot (pathEnd b rest) - pot b := by omega
    exact ⟨⟨ok.1, h₃⟩, ih b ok.2 h₄⟩

theorem tight_cycle_of_zero_debt {α : Type}
    (E : α → α → Prop) (w : α → α → Int) (pot : α → Int)
    (h : ∀ a b, E a b → w a b ≤ pot b - pot a)
    (a : α) (xs : List α) (ok : pathOK E a xs)
    (closed : pathEnd a xs = a)
    (zero : pathWeight w a xs = 0) :
    pathOK (fun x y => E x y ∧ w x y = pot y - pot x) a xs := by
  apply tight_path_of_potential_equality E w pot h a xs ok
  rw [closed, zero]
  omega

theorem size_bound_of_edge_potential {α : Type}
    (E : α → α → Prop) (size pot : α → Int)
    (h : ∀ a b, E a b → size b - size a ≤ pot b - pot a)
    (a : α) (xs : List α) (ok : pathOK E a xs) :
    size (pathEnd a xs) ≤ size a + pot (pathEnd a xs) - pot a := by
  induction xs generalizing a with
  | nil =>
    simp [pathEnd]
  | cons b rest ih =>
    change E a b ∧ pathOK E b rest at ok
    simp only [pathEnd]
    have h₁ := h a b ok.1
    have h₂ := ih b ok.2
    omega

/-- An actual infinite trajectory cannot repeatedly return with a strictly
    smaller natural-number certificate rank.  To apply this to P53, prove
    that every hypothetical persistent orbit reaches a true return root,
    and each such root's certified actual continuation either breaks the
    persistence premise or reaches a later root of lower rank. -/
theorem noInfiniteStrictReturns {α : Type}
    (s : Nat → α) (root : α → Prop) (rank : α → Nat)
    (start : ∃ i, root (s i))
    (next : ∀ i, root (s i) →
      ∃ j, i < j ∧ root (s j) ∧ rank (s j) < rank (s i)) :
    False := by
  have H : ∀ n i, root (s i) → rank (s i) ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro i hi hr
      obtain ⟨j, hj, hjr, hd⟩ := next i hi
      omega
    | succ n ih =>
      intro i hi hr
      obtain ⟨j, hj, hjr, hd⟩ := next i hi
      have hn : rank (s j) ≤ n := by omega
      exact ih j hjr hn
  obtain ⟨i, hi⟩ := start
  exact H (rank (s i)) i hi (Nat.le_refl _)

end P196.PersistentP53Abstract

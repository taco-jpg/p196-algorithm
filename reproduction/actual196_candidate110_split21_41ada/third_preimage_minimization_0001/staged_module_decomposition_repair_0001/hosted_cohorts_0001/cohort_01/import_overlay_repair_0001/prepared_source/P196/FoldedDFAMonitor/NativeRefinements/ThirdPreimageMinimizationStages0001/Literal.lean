import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def originalStates : Nat := 7877
def quotientStates : Nat := 5817

namespace StagedData

inductive ChunkedLiteral (α : Type) : Nat → Type where
  | leaf {n : Nat} (xs : Array α) (hsize : xs.size = n) :
      ChunkedLiteral α n
  | join {m n : Nat} (left : ChunkedLiteral α m)
      (right : ChunkedLiteral α n) : ChunkedLiteral α (m + n)

def ChunkedLiteral.values {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) : Array α :=
  match tree with
  | .leaf xs _ => xs
  | .join left right => ChunkedLiteral.values left ++ ChunkedLiteral.values right

def ChunkedLiteral.read {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) (i : Nat) (fallback : α) : α :=
  match tree with
  | .leaf xs _ => xs.getD i fallback
  | @ChunkedLiteral.join _ m _ left right =>
      if i < m then ChunkedLiteral.read left i fallback else ChunkedLiteral.read right (i - m) fallback

private theorem array_getD_append (xs ys : Array α) (i : Nat) (fallback : α) :
    (xs ++ ys).getD i fallback =
      if i < xs.size then xs.getD i fallback
      else ys.getD (i - xs.size) fallback := by
  by_cases hi : i < xs.size
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi, if_true]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi, if_false]

private theorem ChunkedLiteral.size_eq {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) : tree.values.size = n := by
  induction tree with
  | leaf _ hsize => exact hsize
  | join left right ihLeft ihRight =>
      change (left.values ++ right.values).size = _
      rw [Array.size_append, ihLeft, ihRight]

private theorem ChunkedLiteral.read_eq {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) (i : Nat) (fallback : α) :
    tree.read i fallback = tree.values.getD i fallback := by
  induction tree generalizing i fallback with
  | leaf _ _ => rfl
  | @join m _ left right ihLeft ihRight =>
      change (if i < m then left.read i fallback
        else right.read (i - m) fallback) =
        (left.values ++ right.values).getD i fallback
      rw [array_getD_append, ChunkedLiteral.size_eq left]
      by_cases hi : i < m
      · simp only [hi, if_true]
        exact ihLeft i fallback
      · simp only [hi, if_false]
        exact ihRight (i - m) fallback

@[noinline]
def literalLeaf {α : Type} {n : Nat} (xs : Array α)
    (hsize : xs.size = n) : ChunkedLiteral α n :=
  .leaf xs hsize

@[noinline]
def literalJoin {α : Type} {m n : Nat}
    (left : ChunkedLiteral α m) (right : ChunkedLiteral α n) :
    ChunkedLiteral α (m + n) :=
  .join left right

/- Keep concrete literal trees outside simplifier traversal. The equalities
below are proved for an abstract tree and used as opaque theorem constants.
This is a reduction-avoidance repair, not a localization of the saved OOM. -/
theorem literal_read_eq {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) (i : Nat) (fallback : α) :
    tree.read i fallback = tree.values.getD i fallback :=
  tree.read_eq i fallback

theorem literal_read_getD_eq {n : Nat}
    (tree : ChunkedLiteral (Array Nat) n) (s a : Nat) :
    (tree.read s #[]).getD a 0 = (tree.values.getD s #[]).getD a 0 :=
  congrArg (fun row : Array Nat => row.getD a 0)
    (literal_read_eq tree s #[])

#print axioms literal_read_eq
#print axioms literal_read_getD_eq

end StagedData

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001

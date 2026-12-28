import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Exact all-word output-mask equivalence for the newly constructed depth-three
saved-table automaton and its Moore quotient. This statement does not assert
an original physical-graph correspondence or a closed safe monitor for 196.
All literal arrays come from the completed constructor and new quotient only. -/
namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def originalStates : Nat := 7877
def quotientStates : Nat := 5817

private inductive ChunkedLiteral (α : Type) : Nat → Type where
  | leaf {n : Nat} (xs : Array α) (hsize : xs.size = n) :
      ChunkedLiteral α n
  | join {m n : Nat} (left : ChunkedLiteral α m)
      (right : ChunkedLiteral α n) : ChunkedLiteral α (m + n)

private def ChunkedLiteral.values {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) : Array α :=
  match tree with
  | .leaf xs _ => xs
  | .join left right => left.values ++ right.values

private def ChunkedLiteral.read {α : Type} {n : Nat}
    (tree : ChunkedLiteral α n) (i : Nat) (fallback : α) : α :=
  match tree with
  | .leaf xs _ => xs.getD i fallback
  | @ChunkedLiteral.join _ m _ left right =>
      if i < m then left.read i fallback else right.read (i - m) fallback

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
private def literalLeaf {α : Type} {n : Nat} (xs : Array α)
    (hsize : xs.size = n) : ChunkedLiteral α n :=
  .leaf xs hsize

@[noinline]
private def literalJoin {α : Type} {m n : Nat}
    (left : ChunkedLiteral α m) (right : ChunkedLiteral α n) :
    ChunkedLiteral α (m + n) :=
  .join left right

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001

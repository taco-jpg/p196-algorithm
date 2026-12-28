import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! UNCOMPILED representation-repair draft. Literal chunks and the existing
public declarations are not yet integrated. No certificate has been evaluated. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageRepresentationRepairDraft

private structure ChunkedLiteral (α : Type) (n : Nat) where
  values : Array α
  read : Nat → α → α
  size_eq : values.size = n
  read_eq : ∀ i fallback, read i fallback = values.getD i fallback

private theorem array_getD_append (xs ys : Array α) (i : Nat) (fallback : α) :
    (xs ++ ys).getD i fallback =
      if i < xs.size then xs.getD i fallback
      else ys.getD (i - xs.size) fallback := by
  by_cases hi : i < xs.size
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi, if_true]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi, if_false]

private def literalLeaf {α : Type} {n : Nat} (xs : Array α)
    (hsize : xs.size = n) : ChunkedLiteral α n where
  values := xs
  read := fun i fallback => xs.getD i fallback
  size_eq := hsize
  read_eq := by intro i fallback; rfl

private def literalJoin {α : Type} {m n : Nat}
    (left : ChunkedLiteral α m) (right : ChunkedLiteral α n) :
    ChunkedLiteral α (m + n) where
  values := left.values ++ right.values
  read := fun i fallback =>
    if i < m then left.read i fallback else right.read (i - m) fallback
  size_eq := by rw [Array.size_append, left.size_eq, right.size_eq]
  read_eq := by
    intro i fallback
    rw [array_getD_append, left.size_eq]
    by_cases hi : i < m
    · simp only [hi, if_true]
      exact left.read_eq i fallback
    · simp only [hi, if_false]
      exact right.read_eq (i - m) fallback

end Agent104.DFASafety.NativeRefinements.ThirdPreimageRepresentationRepairDraft

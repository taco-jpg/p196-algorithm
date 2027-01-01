import P196.OriginalMotifCertificate

/-!
A necessary layout condition for a returning nonconstant-motif frame.
The insertion predicate is on the original folded half-row, with its true
center fixed. Expanding the symmetric coefficient row creates two reflected
insertions. This file proves no evaluation of the large cloud search grid.
-/
namespace P196.OriginalMotifInsertion

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

def SingleInsertion (xs ys : List Nat) : Prop :=
  ∃ left inserted right : List Nat,
    xs = left ++ right ∧ ys = (left ++ inserted) ++ right

def HalfInsertion (u v : Word) : Prop :=
  u.center = v.center ∧ SingleInsertion u.pairs v.pairs

def fullCoefficients (w : Word) : List Nat :=
  (w.pairs ++ w.center.toList) ++ w.pairs.reverse

def actualHalfWord (q : Nat → Nat) (L n : Nat) : Word :=
  foldPrefix (OverflowCarryNormalization.iterPairs q L n).1
    (OverflowCarryNormalization.iterPairs q L n).2

/-- Literal private addition adapter credited to OriginalMotifCertificate. -/
private theorem power_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih

/-- Nonnegative exponent growth in the same frame inserts one contiguous
block into the half-row and leaves the actual center unchanged. -/
theorem frame_growth_half_insertion (f : Frame) (k added : Nat) :
    HalfInsertion (f.word k) (f.word (k + added)) := by
  refine ⟨rfl, f.left ++ motifPower f.motif (k + 1),
    motifPower f.motif added, f.right, rfl, ?_⟩
  change (f.left ++ motifPower f.motif ((k + added) + 1)) ++ f.right =
    ((f.left ++ motifPower f.motif (k + 1)) ++ motifPower f.motif added) ++
      f.right
  rw [show (k + added) + 1 = (k + 1) + added by omega, power_add]
  simp only [List.append_assoc]

/-- A supplied return of one certificate phase along the SAME original
iterated row must pass the half-row insertion condition. The finite phase
edges, safety tests and actual entry still have their original obligations. -/
theorem supplied_motif_return_requires_half_insertion
    {p : Nat} (C : MotifCertificate p) (i : Fin p)
    (q : Nat → Nat) (L n period k added : Nat)
    (hstart : actualHalfWord q L n = (C.frame i).word k)
    (hreturn : actualHalfWord q L (n + period) =
      (C.frame i).word (k + added)) :
    HalfInsertion (actualHalfWord q L n)
      (actualHalfWord q L (n + period)) := by
  rw [hstart, hreturn]
  exact frame_growth_half_insertion (C.frame i) k added

/-- In the complete symmetric coefficient row the same change is reflected
on both sides of the true center, rather than being one full-row insertion. -/
theorem half_insertion_full_row_layout (u v : Word) (h : HalfInsertion u v) :
    ∃ left inserted right : List Nat,
      u.pairs = left ++ right ∧
      fullCoefficients v =
        left ++ inserted ++ right ++ u.center.toList ++
          right.reverse ++ inserted.reverse ++ left.reverse := by
  rcases h with ⟨hc, left, inserted, right, hu, hv⟩
  refine ⟨left, inserted, right, hu, ?_⟩
  simp only [fullCoefficients, hv, ← hc, List.reverse_append,
    List.append_assoc]

#print axioms frame_growth_half_insertion
#print axioms supplied_motif_return_requires_half_insertion
#print axioms half_insertion_full_row_layout

end P196.OriginalMotifInsertion

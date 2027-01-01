import P196.OriginalMotifInsertion

namespace P196.OriginalMotifInsertion

open Agent107.FoldedTransducer P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example : List Nat → List Nat → Prop :=
  P196.OriginalMotifInsertion.SingleInsertion

example : Word → Word → Prop :=
  P196.OriginalMotifInsertion.HalfInsertion

example : Word → List Nat :=
  P196.OriginalMotifInsertion.fullCoefficients

example : (Nat → Nat) → Nat → Nat → Word :=
  P196.OriginalMotifInsertion.actualHalfWord

example : ∀ (f : Frame) (k added : Nat),
    HalfInsertion (f.word k) (f.word (k + added)) :=
  P196.OriginalMotifInsertion.frame_growth_half_insertion

example : ∀ {p : Nat} (C : MotifCertificate p) (i : Fin p)
    (q : Nat → Nat) (L n period k added : Nat)
    (hstart : actualHalfWord q L n = (C.frame i).word k)
    (hreturn : actualHalfWord q L (n + period) =
      (C.frame i).word (k + added)),
    HalfInsertion (actualHalfWord q L n)
      (actualHalfWord q L (n + period)) :=
  P196.OriginalMotifInsertion.supplied_motif_return_requires_half_insertion

example : ∀ (u v : Word) (h : HalfInsertion u v),
    ∃ left inserted right : List Nat,
      u.pairs = left ++ right ∧
      fullCoefficients v =
        left ++ inserted ++ right ++ u.center.toList ++
          right.reverse ++ inserted.reverse ++ left.reverse :=
  P196.OriginalMotifInsertion.half_insertion_full_row_layout

#print axioms P196.OriginalMotifInsertion.frame_growth_half_insertion
#print axioms P196.OriginalMotifInsertion.supplied_motif_return_requires_half_insertion
#print axioms P196.OriginalMotifInsertion.half_insertion_full_row_layout

end P196.OriginalMotifInsertion

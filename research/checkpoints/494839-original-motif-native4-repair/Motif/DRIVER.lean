import P196.OriginalMotifCertificate

namespace P196.OriginalMotifCertificate

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false

example : (B : List Nat) → Nat → List Nat :=
  P196.OriginalMotifCertificate.motifPower

example : Type := P196.OriginalMotifCertificate.Frame

example : ∀ (f : Frame) (k : Nat), Word :=
  P196.OriginalMotifCertificate.Frame.word

example : Frame → Frame → Type :=
  P196.OriginalMotifCertificate.MotifEdge

example : ∀ {a b : Frame} (e : MotifEdge a b) (k : Nat),
    Ready (a.word k) ∧ stepWord (a.word k) = b.word (k + e.added) :=
  P196.OriginalMotifCertificate.motif_edge_sound

example : Nat → Type :=
  P196.OriginalMotifCertificate.MotifCertificate

example : ∀ {p : Nat} (C : MotifCertificate p) (i : Fin p) (k : Nat),
    Ready ((C.frame i).word k) ∧ ¬ FiniteBad ((C.frame i).word k) :=
  P196.OriginalMotifCertificate.motif_family_safe

example : ∀ {p : Nat} (C : MotifCertificate p) (i : Fin p) (k : Nat),
    Lychrel196.IsLychrel (V ((C.frame i).word k)) :=
  P196.OriginalMotifCertificate.motif_family_sound

example : ∀ {p : Nat} (C : MotifCertificate p) (i : Fin p) (k n : Nat)
    (L : Nat) (q d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hprefix : ∀ j, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 j)),
    Lychrel196.Decimal196Conjecture :=
  P196.OriginalMotifCertificate.decimal196_of_finite_motif_certificate

#print axioms P196.OriginalMotifCertificate.motif_edge_sound
#print axioms P196.OriginalMotifCertificate.motif_family_safe
#print axioms P196.OriginalMotifCertificate.motif_family_sound
#print axioms P196.OriginalMotifCertificate.decimal196_of_finite_motif_certificate

end P196.OriginalMotifCertificate

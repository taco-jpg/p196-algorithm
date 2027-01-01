import P196.OriginalMotifCertificate.FrameResidueFilter

open Lychrel196 DecimalDigits DecimalMass
open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.Direct196Overflow.Population (phase orbit_mass_phase)

set_option autoImplicit false
set_option Elab.async false

example
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r)) :
    (phase n + r * f.motif.sum) % 9 = phase (n + p) := by
  exact @P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_phase_residue f d e L M n p k r hFirst hLast hFrameFirst hFrameLast

example
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hNeutral : 9 ∣ r * f.motif.sum) :
    p % 6 = 0 := by
  exact @P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_neutral_product_clock f d e L M n p k r hFirst hLast hFrameFirst hFrameLast hNeutral

example
    (f : Frame) (d e : Nat → Nat) (L M n k : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + 40)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + 2)) :
    (n % 2 = 0 ∧ f.motif.sum % 9 = 3) ∨
      (n % 2 = 1 ∧ f.motif.sum % 9 = 6) := by
  exact @P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_two_copy_forty_residue f d e L M n k hFirst hLast hFrameFirst hFrameLast

#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_phase_residue
#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_neutral_product_clock
#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_two_copy_forty_residue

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

example
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r)) :
    wordSum (columnSum e M) M =
        wordSum (columnSum d L) L + 2 * (r * f.motif.sum) ∧
      digitSum (orbit 196 (n + p)) =
        digitSum (orbit 196 n) + r * f.motif.sum := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_mass_change f d e L M n p k r hFirst hLast hFrameFirst hFrameLast

example (t : Nat) :
    digitSum (orbit 196 t) % 9 = phase t := by
  exact @P196.Direct196Overflow.Population.orbit_mass_phase t

example (n p K : Nat)
    (hMass : digitSum (orbit 196 (n + p)) =
      digitSum (orbit 196 n) + 9 * K) :
    p % 6 = 0 := by
  exact @P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock n p K hMass

example (t : Nat) :
    P196.Direct196Overflow.Population.phase t =
    (if t%6=0 then 7 else if t%6=1 then 5 else if t%6=2 then 1 else
  if t%6=3 then 2 else if t%6=4 then 4 else 8) := by
  rfl

#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_phase_residue
#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_neutral_product_clock
#print axioms P196.OriginalMotifCertificate.FrameResidueFilter.decimal196_frame_two_copy_forty_residue
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_mass_change
#print axioms P196.Direct196Overflow.Population.orbit_mass_phase
#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock
#print axioms P196.Direct196Overflow.Population.phase

import P196.OriginalMotifCertificate.NeutralMassBridge

open Lychrel196 DecimalDigits DecimalMass FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example (f : Frame) (k : Nat) :
    wordSum (columns (f.word k)) (width (f.word k)) =
      2 * (f.left.sum + (k + 1) * f.motif.sum + f.right.sum) +
        f.center.getD 0 := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass f k

example (f : Frame) (k r : Nat) :
    wordSum (columns (f.word (k + r))) (width (f.word (k + r))) =
      wordSum (columns (f.word k)) (width (f.word k)) +
        2 * (r * f.motif.sum) := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass_change f k r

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

example
    (f : Frame) (d e : Nat → Nat) (L M n p k r m : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hMotifMass : f.motif.sum = 9 * m) :
    wordSum (columnSum e M) M =
        wordSum (columnSum d L) L + 18 * (r * m) ∧
      p % 6 = 0 := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_neutral_mass_clock f d e L M n p k r m hFirst hLast hFrameFirst hFrameLast hMotifMass

example
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hMotifMass : 9 ∣ f.motif.sum) :
    p % 6 = 0 := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_divisible_motif_clock f d e L M n p k r hFirst hLast hFrameFirst hFrameLast hMotifMass

example
    (f : Frame) (d e : Nat → Nat) (L M n k : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + 40)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + 2))
    (hMotif : f.motif = [7, 10, 10, 7, 2]) :
    False := by
  exact @P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_tile_two_copy_forty_impossible f d e L M n k hFirst hLast hFrameFirst hFrameLast hMotif

#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass_change
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_mass_change
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_neutral_mass_clock
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_divisible_motif_clock
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_tile_two_copy_forty_impossible

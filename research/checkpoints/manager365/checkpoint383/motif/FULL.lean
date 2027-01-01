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

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact @NormalizationBridge.canonical_admissible n d L hc

example (a b : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → a i = b i) : wordSum a L = wordSum b L := by
  exact @DecimalMass.wordSum_congr a b L h

example (d : Nat → Nat) (L : Nat) :
    wordSum d (L + 1) = d 0 + wordSum (fun i => d (i + 1)) L := by
  exact @DecimalMass.wordSum_shift d L

example (d : Nat → Nat) (L : Nat) :
    wordSum (columnSum d L) L = 2 * wordSum d L := by
  exact @DecimalMass.wordSum_columns d L

example (d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ 9) :
    digitSum (value d L) = wordSum d L := by
  exact @DecimalMass.digitSum_value d L hd

example (n p K : Nat)
    (hMass : digitSum (orbit 196 (n + p)) =
      digitSum (orbit 196 n) + 9 * K) :
    p % 6 = 0 := by
  exact @P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock n p K hMass

example (f : Frame) (k : Nat) :
    P196.OriginalMotifCertificate.Frame.word f k =
    (⟨(f.left ++ motifPower f.motif (k + 1)) ++ f.right, f.center⟩) := by
  exact rfl

example (L : Nat) (q : Nat → Nat) :
    Agent107.FoldedTransducer.inputCenter L q =
    (if L % 2 = 0 then none else some (q (L / 2))) := by
  exact rfl

example (L : Nat) (q : Nat → Nat) :
    Agent107.FoldedTransducer.foldPrefix L q =
    (⟨List.ofFn (fun i : Fin (L / 2) => q i.val), inputCenter L q⟩) := by
  exact rfl

example (w : Word) :
    Agent104.DFASafety.FinitePrefixCertificate.fullCoefficients w =
    (w.pairs ++ w.center.toList ++ w.pairs.reverse) := by
  exact rfl

example (w : Word) :
    Agent104.DFASafety.FinitePrefixCertificate.width w =
    ((fullCoefficients w).length) := by
  exact rfl

example (w : Word) (i : Nat) :
    Agent104.DFASafety.FinitePrefixCertificate.columns w i =
    ((fullCoefficients w).getD i 0) := by
  exact rfl

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := by
  exact Iff.rfl

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := by
  exact rfl

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl

example (B : List Nat) : motifPower B 0 = [] := by
  rfl

example (B : List Nat) (m : Nat) :
    motifPower B (m + 1) = B ++ motifPower B m := by
  rfl

example (d : Nat → Nat) : wordSum d 0 = 0 := by
  rfl

example (d : Nat → Nat) (L : Nat) :
    wordSum d (L + 1) = wordSum d L + d L := by
  rfl

example (left motif right : List Nat) (center : Option Nat) : Frame :=
  ⟨left, motif, right, center⟩

example (pairs : List Nat) (center : Option Nat) : Word :=
  ⟨pairs, center⟩

example (n : Nat) : Nat := DecimalMass.digitSum n

example (n : Nat) : Nat → Nat := Lychrel196.orbit n

#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.frame_column_mass_change
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_mass_change
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_neutral_mass_clock
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_frame_divisible_motif_clock
#print axioms P196.OriginalMotifCertificate.NeutralMassBridge.decimal196_tile_two_copy_forty_impossible
#print axioms NormalizationBridge.canonical_admissible
#print axioms DecimalMass.wordSum_congr
#print axioms DecimalMass.wordSum_shift
#print axioms DecimalMass.wordSum_columns
#print axioms DecimalMass.digitSum_value
#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock
#print axioms P196.OriginalMotifCertificate.Frame.word
#print axioms Agent107.FoldedTransducer.inputCenter
#print axioms Agent107.FoldedTransducer.foldPrefix
#print axioms Agent104.DFASafety.FinitePrefixCertificate.fullCoefficients
#print axioms Agent104.DFASafety.FinitePrefixCertificate.width
#print axioms Agent104.DFASafety.FinitePrefixCertificate.columns
#print axioms DecimalDigits.Canonical
#print axioms DecimalDigits.columnSum
#print axioms DecimalDigits.reflected
#print axioms FoldedDecimal.Admissible
#print axioms P196.OriginalMotifCertificate.motifPower
#print axioms DecimalMass.wordSum
#print axioms P196.OriginalMotifCertificate.Frame
#print axioms Agent107.FoldedTransducer.Word
#print axioms DecimalMass.digitSum
#print axioms Lychrel196.orbit

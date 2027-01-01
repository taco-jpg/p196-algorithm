import P196.OriginalMotifCertificate
import P196.Direct196Overflow.NeutralMassClock

/-!
Exact full-column mass for the original Frame representation.
The SAME Frame keeps both caps and its arbitrary true center fixed.
Frame.word k contains k + 1 motif copies. Actual applications require
two supplied canonical orbit rows and both exact original folded entries.
No occurrence, return, finite certificate, or orbit safety is asserted.
SOURCE_ONLY_UNCOMPILED: no compiler or native invocation accompanies this source.
-/
namespace P196.OriginalMotifCertificate.NeutralMassBridge

open Lychrel196 DecimalDigits DecimalMass FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.Direct196Overflow.NeutralMassClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/- The next three private declarations are literal copies from
P196.OriginalArithmeticGuard.Numeric, source fc28b55eeba930a908f10acdf017c1641eb97929.
They are private there, so this module does not claim an imported public call. -/
private theorem full_fold {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    fullCoefficients (foldPrefix L q) = List.ofFn fun i : Fin L => q i.val := by
  let xs := List.ofFn fun i : Fin (L / 2) => q i.val
  let ys := (inputCenter L q).toList
  have hx : xs.length = L / 2 := List.length_ofFn
  have hy : ys.length = L % 2 := by
    unfold ys inputCenter
    split
    · simp <;> omega
    · simp <;> omega
  change xs ++ ys ++ xs.reverse = _
  apply List.ext_getElem
  · rw [List.length_append, List.length_append, List.length_reverse, hx, hy,
      List.length_ofFn]
    omega
  · intro i hi hj
    have hiL : i < L := by simpa using hj
    rw [List.getElem_ofFn]
    by_cases hl : i < (xs ++ ys).length
    · rw [List.getElem_append_left hl]
      by_cases h : i < xs.length
      · rw [List.getElem_append_left h]
        unfold xs
        rw [List.getElem_ofFn]
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        rw [List.length_append] at hl
        have hi' : i = L / 2 := by omega
        have hm : L % 2 ≠ 0 := by omega
        simp [ys, inputCenter, hm, hx, hi']
    · rw [List.getElem_append_right (Nat.le_of_not_gt hl), List.getElem_reverse]
      rw [List.length_append] at hl
      unfold xs
      rw [List.getElem_ofFn]
      simp only [List.length_append, List.length_ofFn, hy]
      rw [show L / 2 - 1 - (i - (L / 2 + L % 2)) = L - 1 - i by omega]
      exact (ha.2.2.2.1 i hiL).symm

private theorem width_foldPrefix {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) : width (foldPrefix L q) = L := by
  unfold width
  rw [full_fold ha, List.length_ofFn]

private theorem columns_foldPrefix {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) :
    ∀ i, i < L → columns (foldPrefix L q) i = q i := by
  intro i hi
  simp only [columns, full_fold ha, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos hi, Option.getD_some]

private theorem wordSum_list (xs : List Nat) :
    wordSum (fun i => xs.getD i 0) xs.length = xs.sum := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
      rw [List.length_cons, wordSum_shift]
      change q + wordSum (fun i => xs.getD i 0) xs.length = q + xs.sum
      rw [ih]

private theorem motifPower_sum (B : List Nat) (m : Nat) :
    (motifPower B m).sum = m * B.sum := by
  induction m with
  | zero => simp only [motifPower, List.sum_nil, Nat.zero_mul]
  | succ m ih =>
      simp only [motifPower, List.sum_append, ih, Nat.succ_mul]
      omega

/-- Full physical mass: paired coefficients occur twice, the true center once. -/
theorem frame_column_mass (f : Frame) (k : Nat) :
    wordSum (columns (f.word k)) (width (f.word k)) =
      2 * (f.left.sum + (k + 1) * f.motif.sum + f.right.sum) +
        f.center.getD 0 := by
  change wordSum (fun i => (fullCoefficients (f.word k)).getD i 0)
    (fullCoefficients (f.word k)).length = _
  rw [wordSum_list]
  simp only [fullCoefficients, Frame.word, List.sum_append,
    List.sum_reverse, motifPower_sum]
  cases hc : f.center with
  | none =>
      simp only [hc, Option.toList_none, List.sum_nil, Option.getD_none]
      omega
  | some c =>
      simp only [hc, Option.toList_some, List.sum_cons, List.sum_nil,
        Option.getD_some]
      omega

/-- A k-to-k+r change inserts exactly r copies, despite the k+1 convention. -/
theorem frame_column_mass_change (f : Frame) (k r : Nat) :
    wordSum (columns (f.word (k + r))) (width (f.word (k + r))) =
      wordSum (columns (f.word k)) (width (f.word k)) +
        2 * (r * f.motif.sum) := by
  have copies : (k + r + 1) * f.motif.sum =
      (k + 1) * f.motif.sum + r * f.motif.sum := by
    rw [show k + r + 1 = (k + 1) + r by omega, Nat.add_mul]
  rw [frame_column_mass, frame_column_mass]
  omega

private theorem canonical_frame_mass (N : Nat) (d : Nat → Nat)
    (L : Nat) (f : Frame) (k : Nat)
    (hCanonical : Canonical N d L)
    (hFrame : foldPrefix L (columnSum d L) = f.word k) :
    wordSum (columnSum d L) L =
      wordSum (columns (f.word k)) (width (f.word k)) := by
  have ha := NormalizationBridge.canonical_admissible N d L hCanonical
  have hw := width_foldPrefix ha
  have hc := columns_foldPrefix ha
  rw [hFrame] at hw hc
  rw [hw]
  exact (wordSum_congr _ _ _ hc).symm

private theorem canonical_column_mass (N : Nat) (d : Nat → Nat) (L : Nat)
    (hCanonical : Canonical N d L) :
    wordSum (columnSum d L) L = 2 * digitSum N := by
  rw [wordSum_columns, ← digitSum_value d L hCanonical.2.1,
    hCanonical.2.2.2]

/-- Both entries describe complete actual column rows at the stated times.
The same digit functions and widths are retained in the mass conclusion. -/
theorem decimal196_frame_mass_change
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r)) :
    wordSum (columnSum e M) M =
        wordSum (columnSum d L) L + 2 * (r * f.motif.sum) ∧
      digitSum (orbit 196 (n + p)) =
        digitSum (orbit 196 n) + r * f.motif.sum := by
  have first := canonical_frame_mass (orbit 196 n) d L f k hFirst hFrameFirst
  have last := canonical_frame_mass (orbit 196 (n + p)) e M f (k + r)
    hLast hFrameLast
  have mass := frame_column_mass_change f k r
  rw [← last, ← first] at mass
  refine ⟨mass, ?_⟩
  have firstDigits := canonical_column_mass (orbit 196 n) d L hFirst
  have lastDigits := canonical_column_mass (orbit 196 (n + p)) e M hLast
  rw [firstDigits, lastDigits] at mass
  omega

/-- The full 18K bridge is supplied by the two actual Frame entries.
Only the existing neutral-digit-mass clock theorem is consumed. -/
theorem decimal196_frame_neutral_mass_clock
    (f : Frame) (d e : Nat → Nat) (L M n p k r m : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hMotifMass : f.motif.sum = 9 * m) :
    wordSum (columnSum e M) M =
        wordSum (columnSum d L) L + 18 * (r * m) ∧
      p % 6 = 0 := by
  have changed := decimal196_frame_mass_change f d e L M n p k r
    hFirst hLast hFrameFirst hFrameLast
  have scale : 2 * (r * f.motif.sum) = 18 * (r * m) := by
    rw [hMotifMass, Nat.mul_left_comm r 9 m]
    omega
  have digits : digitSum (orbit 196 (n + p)) =
      digitSum (orbit 196 n) + 9 * (r * m) := by
    calc
      _ = digitSum (orbit 196 n) + r * f.motif.sum := changed.2
      _ = digitSum (orbit 196 n) + 9 * (r * m) := by
        rw [hMotifMass, Nat.mul_left_comm r 9 m]
  exact ⟨by simpa only [scale] using changed.1,
    decimal196_neutral_digit_mass_clock n p (r * m) digits⟩

/-- Divisibility of the motif sum constrains only the supplied actual clock. -/
theorem decimal196_frame_divisible_motif_clock
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hMotifMass : 9 ∣ f.motif.sum) :
    p % 6 = 0 := by
  rcases hMotifMass with ⟨m, hm⟩
  exact (decimal196_frame_neutral_mass_clock f d e L M n p k r m
    hFirst hLast hFrameFirst hFrameLast hm).2

/-- Conditional impossibility of the actual forty-step two-copy return.
Caps and arbitrary true center remain the SAME Frame in both entries. -/
theorem decimal196_tile_two_copy_forty_impossible
    (f : Frame) (d e : Nat → Nat) (L M n k : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + 40)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + 2))
    (hMotif : f.motif = [7, 10, 10, 7, 2]) :
    False := by
  have neutral : 9 ∣ f.motif.sum := by
    rw [hMotif]
    exact ⟨4, rfl⟩
  have clock := decimal196_frame_divisible_motif_clock
    f d e L M n 40 k 2 hFirst hLast hFrameFirst hFrameLast neutral
  omega

#print axioms frame_column_mass
#print axioms frame_column_mass_change
#print axioms decimal196_frame_mass_change
#print axioms decimal196_frame_neutral_mass_clock
#print axioms decimal196_frame_divisible_motif_clock
#print axioms decimal196_tile_two_copy_forty_impossible

end P196.OriginalMotifCertificate.NeutralMassBridge

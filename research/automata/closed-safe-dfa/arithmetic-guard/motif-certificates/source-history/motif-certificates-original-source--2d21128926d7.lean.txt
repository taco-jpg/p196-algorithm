import P196.OriginalMotifZeroDefectEntry

/-!
Every zero-defect, nonempty-motif representation of one exact escape Word
fails the original closed low-carry condition, with both full caps retained.
The complete Frame is reconstructed from its literal word by take/drop cuts.
The finite proposition ranges only over the three bounded cut indices for
this one six-letter word. It is ordinary Lean proof source, not an external
arithmetic search or an all-orbit assertion.

lowCarry/path_low are literal local copies from ScalarEscape6ff288.
power_length is the literal private adapter from qualified CycleBudgeta205.
No private imported name is called. Only qualified ZeroDefectEntry is imported.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifEscapeAllFrames

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def lowCarry : Nat → List Nat → Nat
  | c, [] => c
  | c, q :: xs => lowCarry ((q + c) / 10) xs

private theorem path_low {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) :
    lowCarry s.low xs = t.low := by
  induction h with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
      have hl : t.low = (q + s.low) / 10 := by
        rw [he.2.2.2.2]
        rfl
      change lowCarry ((q + s.low) / 10) xs = u.low
      rw [← hl]
      exact ih

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

private def escapePairs : List Nat := [17,9,9,10,9,8]

private def escapeWord : Word := ⟨escapePairs, none⟩

private def cutFrame (l m k : Nat) : Frame :=
  ⟨escapePairs.take l, (escapePairs.drop l).take m,
    escapePairs.drop (l + m * (k + 1)), none⟩

/-- Literal reconstruction retains the entire left cap, motif, right cap,
and actual Option center. No edge, defect, or digit premise is used here. -/
private theorem frame_reconstruct (a : Frame) (k : Nat)
    (hWord : a.word k = escapeWord) :
    a = cutFrame a.left.length a.motif.length k := by
  have hpairs :
      (a.left ++ motifPower a.motif (k + 1)) ++ a.right = escapePairs :=
    congrArg Word.pairs hWord
  have hcenter : a.center = none := congrArg Word.center hWord
  have hleft : escapePairs.take a.left.length = a.left := by
    rw [← hpairs, List.append_assoc, List.take_left]
  have hmotif : (escapePairs.drop a.left.length).take a.motif.length = a.motif := by
    rw [← hpairs, List.append_assoc, List.drop_left]
    change ((a.motif ++ motifPower a.motif k) ++ a.right).take a.motif.length = a.motif
    rw [List.append_assoc, List.take_left]
  have hsize :
      (a.left ++ motifPower a.motif (k + 1)).length =
        a.left.length + a.motif.length * (k + 1) := by
    rw [List.length_append, power_length]
  have hright :
      escapePairs.drop (a.left.length + a.motif.length * (k + 1)) = a.right := by
    rw [← hpairs, ← hsize, List.drop_left]
  cases a with
  | mk left motif right center =>
      change (⟨left, motif, right, center⟩ : Frame) =
        ⟨escapePairs.take left.length, (escapePairs.drop left.length).take motif.length,
          escapePairs.drop (left.length + motif.length * (k + 1)), none⟩
      change center = none at hcenter
      rw [hleft, hmotif, hright, hcenter]

private theorem cut_bounds (a : Frame) (k : Nat)
    (hNonempty : a.motif ≠ []) (hWord : a.word k = escapeWord) :
    a.left.length < 7 ∧ a.motif.length < 7 ∧ k < 7 := by
  have hpairs :
      (a.left ++ motifPower a.motif (k + 1)) ++ a.right = escapePairs :=
    congrArg Word.pairs hWord
  have hlength := congrArg List.length hpairs
  simp only [List.length_append, power_length] at hlength
  change a.left.length + a.motif.length * (k + 1) + a.right.length = 6 at hlength
  have hmpos : 0 < a.motif.length := List.length_pos_iff.mpr hNonempty
  have hmlow : a.motif.length ≤ a.motif.length * (k + 1) := by
    have h := Nat.mul_le_mul_left a.motif.length (show 1 ≤ k + 1 by omega)
    simpa only [Nat.mul_one] using h
  have hklow : k + 1 ≤ a.motif.length * (k + 1) := by
    have h := Nat.mul_le_mul_right (k + 1) (show 1 ≤ a.motif.length by omega)
    simpa only [Nat.one_mul] using h
  omega

/- The finite check includes exact word equality, the full central defect,
nonempty motif, and the necessary original low-carry return equation. -/
set_option maxRecDepth 100000 in
private theorem finite_cut_obstruction :
    ∀ l m k : Fin 7,
      (cutFrame l.val m.val k.val).motif ≠ [] →
      (cutFrame l.val m.val k.val).word k.val = escapeWord →
      centralDefect (cutFrame l.val m.val k.val) = 0 →
      lowCarry (lowCarry 0 (cutFrame l.val m.val k.val).left)
          (cutFrame l.val m.val k.val).motif ≠
        lowCarry 0 (cutFrame l.val m.val k.val).left := by
  decide

/-- No nonempty zero-defect Frame representation of the exact escape word
has any outgoing original MotifEdge. All decompositions and exponents occur
in the statement; no particular left or right boundary is assumed. -/
theorem escape_word_zero_defect_no_outgoing
    (a b : Frame) (k : Nat)
    (hNonempty : a.motif ≠ [])
    (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))
    (hZero : centralDefect a = 0) :
    ¬ Nonempty (MotifEdge a b) := by
  intro ⟨e⟩
  have hprefix := path_low e.prefixPath
  change lowCarry 0 a.left = e.port.low at hprefix
  have hloop := path_low e.loop
  have hclosed :
      lowCarry (lowCarry 0 a.left) a.motif = lowCarry 0 a.left := by
    rw [hprefix]
    exact hloop
  obtain ⟨hl, hm, hk⟩ := cut_bounds a k hNonempty hWord
  have htest :
      (cutFrame a.left.length a.motif.length k).motif ≠ [] →
      (cutFrame a.left.length a.motif.length k).word k = escapeWord →
      centralDefect (cutFrame a.left.length a.motif.length k) = 0 →
      lowCarry (lowCarry 0 (cutFrame a.left.length a.motif.length k).left)
          (cutFrame a.left.length a.motif.length k).motif ≠
        lowCarry 0 (cutFrame a.left.length a.motif.length k).left :=
    finite_cut_obstruction ⟨a.left.length, hl⟩ ⟨a.motif.length, hm⟩ ⟨k, hk⟩
  rw [← frame_reconstruct a k hWord] at htest
  exact htest hNonempty hWord hZero hclosed

#print axioms P196.OriginalMotifEscapeAllFrames.escape_word_zero_defect_no_outgoing

end P196.OriginalMotifEscapeAllFrames

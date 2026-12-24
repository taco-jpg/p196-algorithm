import P196.Direct196History010.Canonical
import P196.Direct196Nongrowth.ZeroOneZeroPairs.CompleteCore
import P196.Direct196Nongrowth.LocalGrammar
import P196.Drafts.Agent3TwoHistory.ActualWords
import P196.Foundations.Agent1PeriodicZeroNumeric

/-! A functional first-hit consumer for the canonical padding construction.
The supplied columns are the actual columns of one canonical numeral.
This theorem reuses the accepted ordinary palindrome and canonical010 APIs;
it neither reconstructs a source grammar nor asserts membership in orbit196. -/
namespace Direct196Nongrowth.ZeroOneZeroPairs

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- An outer nine, a high interior column, successor outer eighteen, and
small second-successor columns give the exact010 carry history with the
first palindrome occurring at the third ordinary addition. -/
theorem canonical_010_first_hit (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (houter : columnSum d L 0 = 9)
    (hc0 : carry (columnSum d L) L = 0)
    (hhigh : ∃ i, i < L ∧ 10 ≤ columnSum d L i)
    (hnext : nextColumns (columnSum d L) L 0 = 18)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (columnSum d L) L) L j ≤ 9) :
    carry (columnSum d L) L = 0 ∧
    carry (nextColumns (columnSum d L) L) L = 1 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0 ∧
    ¬ Palindrome n ∧
    ¬ Palindrome (step n) ∧
    ¬ Palindrome (step (step n)) ∧
    Palindrome (step (step (step n))) := by
  let d1 := DecimalDigits.output (columnSum d L)
  have hcan1 : Canonical (step n) d1 L :=
    canonical_next_no_overflow n d L hcan hc0
  have hq1 : nextColumns (columnSum d L) L = columnSum d1 L := by
    funext j
    simp only [nextColumns, hc0, if_true, d1]
  have hhead1 : columnSum d1 L 0 = 18 := by
    rw [← hq1]
    exact hnext
  have ha1 : Admissible L (columnSum d1 L) :=
    canonical_admissible (step n) d1 L hcan1
  have hc1' : carry (columnSum d1 L) L = 1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum d1 L) L ha1 (by omega)
  have hc1 : carry (nextColumns (columnSum d L) L) L = 1 := by
    rw [hq1]
    exact hc1'
  let d2 := extended (columnSum d1 L) L
  have hcan2 : Canonical (step (step n)) d2 (L + 1) :=
    canonical_next_overflow (step n) d1 L hcan1 hc1'
  have hq2 : nextColumns (nextColumns (columnSum d L) L) L =
      columnSum d2 (L + 1) := by
    rw [hq1]
    funext j
    simp only [nextColumns, hc1', Nat.one_ne_zero, if_false, d2]
  have hsmall2 : ∀ j, j < L + 1 → columnSum d2 (L + 1) j ≤ 9 := by
    intro j hj
    rw [← hq2]
    exact hsmall j hj
  have hc2' : carry (columnSum d2 (L + 1)) (L + 1) = 0 :=
    ((no_overflow_palindrome_iff d2 (L + 1) hcan2.1 hcan2.2.1).mpr hsmall2).1
  have hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0 := by
    rw [hq2]
    exact hc2'
  have hn0 : ¬ Palindrome n := by
    intro hp
    have hpv : Palindrome (value d L) := by
      rw [hcan.2.2.2]
      exact hp
    have hs := ((palindrome_value_iff d L hcan.2.1 (Or.inr hcan.2.2.1)).mp hpv)
      0 hcan.1
    have hodd := houter
    simp only [columnSum, reflected, Nat.sub_zero] at hodd hs
    omega
  have hn1 : ¬ Palindrome (step n) := by
    intro hp
    have hpv : Palindrome (step (value d L)) := by
      rw [hcan.2.2.2]
      exact hp
    have hlow := (step_palindrome_iff_no_overflow d L hcan.1 hcan.2.1
      hcan.2.2.1 hc0).mp hpv
    obtain ⟨i, hi, hhi⟩ := hhigh
    have hlo := hlow i hi
    omega
  have hn2 : ¬ Palindrome (step (step n)) := by
    intro hp
    have hpv : Palindrome (step (value d1 L)) := by
      rw [hcan1.2.2.2]
      exact hp
    have hpattern := (step_palindrome_iff_overflow d1 L hcan1.1 hcan1.2.1
      hcan1.2.2.1 hc1').mp hpv
    have hhead11 := hpattern.1
    omega
  have hp3 : Palindrome (step (step (step n))) :=
    (Direct196History010.canonical_010_small_iff n d L hcan hc0 hc1 hc2).mpr hsmall
  exact ⟨hc0, hc1, hc2, hn0, hn1, hn2, hp3⟩

#print axioms canonical_010_first_hit

end Direct196Nongrowth.ZeroOneZeroPairs

/-! Consumers of the accepted actual010 small-row bridge and mixed grammar.
No projected-pair sufficiency or assertion that a pattern occurs along
orbit196 is made. The pending complete010 source criterion is not imported. -/
namespace Direct196Nongrowth.ZeroOneZeroPairs

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196

set_option autoImplicit false
set_option Elab.async false

private theorem local_grammar_guard (q : Nat → Nat) (L : Nat)
    (hsrc : LocalSmallGrammar (nextColumns q L) L)
    (i : Nat) (hi : i + 1 < L) :
    nextColumns q L i ≠ 9 → nextColumns q L (i + 1) ≠ 9 →
      reduced (nextColumns q L i) + reduced (nextColumns q L (i + 1)) ≤ 9 := by
  intro hy hz
  have hb := hsrc.2.1 (i + 1) (by omega) hi
  simp only [Nat.add_sub_cancel] at hb
  simpa only [reduced, PaperCompanionRuns.base, PaperCompanionRuns.kap]
    using hb hy hz

/-- Every nonnine successor pair in the supplied accepted mixed grammar
has one of the exact233 source pairs, with its same physical middle state. -/
theorem local_grammar_nonnine_adjacent (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hsrc : LocalSmallGrammar (nextColumns q L) L)
    (i : Nat) (hi : i + 1 < L)
    (hy : nextColumns q L i ≠ 9) (hz : nextColumns q L (i + 1) ≠ 9) :
    Allowed (q i) (q (i + 1)) :=
  profile_nonnine_adjacent q L ha.2.2.1 ha.2.2.2.1 hc i hi hy hz
    (local_grammar_guard q L hsrc i hi hy hz)

private theorem actual196_010_local_grammar
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 1)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 3))) :
    LocalSmallGrammar (nextColumns (columnSum d L) L) L := by
  have ha := canonical_admissible (orbit 196 t) d L hcan
  have ha1 : Admissible L (nextColumns (columnSum d L) L) := by
    simpa only [nextWidth, hc0, if_true] using admissible_next (columnSum d L) L ha
  have hsmall := (Direct196History010.actual196_010_small_iff
    t d L hcan hc0 hc1 hc2).mp hpal
  exact (overflow_small_iff_local (nextColumns (columnSum d L) L) L ha1 hc1).mp hsmall

theorem actual196_010_nonnine_adjacent
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 1)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i : Nat) (hi : i + 1 < L)
    (hy : nextColumns (columnSum d L) L i ≠ 9)
    (hz : nextColumns (columnSum d L) L (i + 1) ≠ 9) :
    Allowed (columnSum d L i) (columnSum d L (i + 1)) := by
  have hsrc := actual196_010_local_grammar t d L hcan hc0 hc1 hc2 hpal
  exact local_grammar_nonnine_adjacent (columnSum d L) L
    (canonical_admissible (orbit 196 t) d L hcan) hc0 hsrc i hi hy hz

/-- All-position obstruction, including odd midpoint-adjacent positions. -/
theorem actual196_010_no_eight_eight
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 1)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i : Nat) (hi : i + 1 < L) :
    ¬ (columnSum d L i = 8 ∧ columnSum d L (i + 1) = 8) := by
  have ha := canonical_admissible (orbit 196 t) d L hcan
  have hsrc := actual196_010_local_grammar t d L hcan hc0 hc1 hc2 hpal
  exact profile_no_eight_eight (columnSum d L) L ha.2.2.1 ha.2.2.2.1
    hc0 i hi (local_grammar_guard (columnSum d L) L hsrc i hi)

#print axioms local_grammar_nonnine_adjacent
#print axioms actual196_010_nonnine_adjacent
#print axioms actual196_010_no_eight_eight

end Direct196Nongrowth.ZeroOneZeroPairs

/-!
SOURCE-ONLY DRAFT. No compiler, replay, or imported audit has run on this file.

Canonical sharpness of the nonnine local-pair projection. Existing complete
normalization, list/index transport, canonical realization and first-hit
theorems are reused. The new construction concerns a freely chosen integer;
it makes no claim of reachability from196.
-/

namespace Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196
open P196.Agent9.InverseFibers

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private abbrev wordColumn (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

private theorem resetChain_not_nine (ss : List Symbol) (h : ResetChain ss)
    (i : Nat) (hi : i < ss.length) : (ss.getD i 0).val ≠ 9 := by
  induction ss generalizing i with
  | nil => simp at hi
  | cons a ss ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      cases ss with
      | nil => simp at hi
      | cons b bs => exact ih h.2.2 i (by simpa using hi)

private theorem resetChain_adjacent (ss : List Symbol) (h : ResetChain ss)
    (i : Nat) (hi : i + 1 < ss.length) :
    reduced (ss.getD i 0).val + reduced (ss.getD (i + 1) 0).val ≤ 9 := by
  induction ss generalizing i with
  | nil => simp at hi
  | cons a ss ih =>
    cases ss with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact h.2.1
      | succ i => exact ih h.2.2 i (by simpa using hi)

private theorem mirror_column_left (xs : List Nat) (i : Nat)
    (hi : i < xs.length) :
    wordColumn (mirror xs) i = wordColumn xs i := by
  unfold wordColumn mirror
  rw [List.getElem?_append_left hi]

private theorem mirror_column_head (xs : List Nat) :
    wordColumn (mirror xs) 0 = xs.headD 0 := by
  cases xs <;> rfl

private theorem map_val_column (ss : List Symbol) (i : Nat)
    (hi : i < ss.length) :
    wordColumn (ss.map Fin.val) i = (ss.getD i 0).val := by
  simp [wordColumn, List.getD_eq_getElem?_getD, hi]

private theorem map_val_head (ss : List Symbol) :
    (ss.map Fin.val).headD 0 = (ss.headD 0).val := by
  cases ss <;> rfl

/-- The repeated even center is safe because this padding ends in zero.
All other mirrored adjacent pairs are reset pairs read in either direction. -/
theorem mirrored_reset_grammar (ss : List Symbol) (hchain : ResetChain ss)
    (hhead : 10 ≤ (ss.headD 0).val)
    (hlast : ss.getD (ss.length - 1) 0 = 0) :
    let V := mirror (ss.map Fin.val)
    (∀ i, i < V.length → wordColumn V i ≠ 9) ∧
      LocalSmallGrammar (wordColumn V) V.length := by
  let m := ss.length
  let V := mirror (ss.map Fin.val)
  let q := wordColumn V
  have hlen : V.length = 2 * m := by
    simp [V, mirror, m, Nat.two_mul]
  have hreverse : V.reverse = V := by simp [V, mirror, List.reverse_append]
  have hsym (i : Nat) (hi : i < 2 * m) :
      q i = q (2 * m - 1 - i) := by
    have hiV : i < V.length := by simpa only [hlen] using hi
    have h := List.getElem?_reverse (l := V) hiV
    rw [hreverse, hlen] at h
    exact congrArg (fun a : Option Nat => a.getD 0) h
  have hleft (i : Nat) (hi : i < m) : q i = (ss.getD i 0).val := by
    exact (mirror_column_left (ss.map Fin.val) i (by simpa only [List.length_map] using hi)).trans
      (map_val_column ss i hi)
  have hnon (i : Nat) (hi : i < 2 * m) : q i ≠ 9 := by
    by_cases him : i < m
    · rw [hleft i him]
      exact resetChain_not_nine ss hchain i him
    · have hj : 2 * m - 1 - i < m := by omega
      rw [hsym i hi, hleft _ hj]
      exact resetChain_not_nine ss hchain _ hj
  have hleftPair (i : Nat) (hip : 0 < i) (hi : i < m) :
      reduced (q (i - 1)) + reduced (q i) ≤ 9 := by
    rw [hleft (i - 1) (by omega), hleft i hi]
    have h := resetChain_adjacent ss hchain (i - 1) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using h
  have hallPairs (i : Nat) (hip : 0 < i) (hi : i < 2 * m) :
      reduced (q (i - 1)) + reduced (q i) ≤ 9 := by
    by_cases him : i < m
    · exact hleftPair i hip him
    · by_cases he : i = m
      · subst i
        have hz : q (m - 1) = 0 := by
          rw [hleft (m - 1) (by omega)]
          exact congrArg Fin.val hlast
        have hm : q m = 0 := by
          rw [hsym m hi, show 2 * m - 1 - m = m - 1 by omega]
          exact hz
        simp [hz, hm, reduced]
      · let j := 2 * m - i
        have hjp : 0 < j := by dsimp [j]; omega
        have hjm : j < m := by dsimp [j]; omega
        have hfirst : q (i - 1) = q j := by
          rw [hsym (i - 1) (by omega)]
          congr 1
          dsimp [j]
          omega
        have hsecond : q i = q (j - 1) := by
          rw [hsym i hi]
          congr 1
          dsimp [j]
          omega
        rw [hfirst, hsecond, Nat.add_comm]
        exact hleftPair j hjp hjm
  have hzero : q 0 = (ss.headD 0).val :=
    (mirror_column_head (ss.map Fin.val)).trans (map_val_head ss)
  change (∀ i, i < V.length → q i ≠ 9) ∧ LocalSmallGrammar q V.length
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hnon i (by simpa only [hlen] using hi)
  · refine ⟨by rw [hzero]; exact hhead, ?_, ?_⟩
    · intro i hip hi _ _
      change reduced (q (i - 1)) + reduced (q i) ≤ 9
      exact hallPairs i hip (by simpa only [hlen] using hi)
    · intro i _ hi hnine
      exact False.elim (hnon i (by rw [hlen] at hi; omega) hnine)

private theorem suffix_outputs_split_zero (r : State) :
    ∃ tail : List Symbol, suffixOutputs r = tail ++ [0] := by
  rcases r with ⟨r, hr⟩
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[0,1], rfl⟩
  · exact ⟨[1], rfl⟩
  · exact ⟨[0,1,1], rfl⟩

private theorem padded_outputs_last_zero (p r : State) (y z : Symbol) :
    let S := paddedOutputs p r y z
    S.getD (S.length - 1) 0 = 0 := by
  obtain ⟨tail, ht⟩ := suffix_outputs_split_zero r
  let before : List Symbol := [18,0,1,0,1,0] ++ prefixOutputs p ++ [y,z] ++ tail
  have he : paddedOutputs p r y z = before ++ [0] := by
    simp [paddedOutputs, before, ht, List.append_assoc]
  change (paddedOutputs p r y z).getD ((paddedOutputs p r y z).length - 1) 0 = 0
  rw [he]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- The complete first successor is globally nonnine, including the seam. -/
theorem padded_target_local_grammar {p q r : State} {x w : Nat} {y z : Symbol}
    (hx : Local y p q x) (hw : Local z q r w)
    (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (hsum : reduced y.val + reduced z.val ≤ 9) :
    let V := mirror ((paddedOutputs p r y z).map Fin.val)
    (∀ i, i < V.length → wordColumn V i ≠ 9) ∧
      LocalSmallGrammar (wordColumn V) V.length := by
  apply mirrored_reset_grammar (paddedOutputs p r y z)
    (padded_reset_chain hx hw hy hz hsum)
  · change 10 ≤ (18 : Symbol).val
    decide
  · exact padded_outputs_last_zero p r y z

/-- The positions of the original pair are retained exactly by the padding. -/
def pairIndex (p : State) : Nat := 6 + (prefixInputs p).length

private theorem prefix_lengths (p : State) :
    (prefixInputs p).length = (prefixOutputs p).length := by
  rcases p with ⟨p, hp⟩
  have hs : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;> rfl

private theorem append_pair_columns (before after : List Nat) (x w : Nat) :
    before.length + 1 < (before ++ x :: w :: after).length ∧
    wordColumn (before ++ x :: w :: after) before.length = x ∧
    wordColumn (before ++ x :: w :: after) (before.length + 1) = w := by
  refine ⟨by simp only [List.length_append, List.length_cons] <;> omega, ?_, ?_⟩
  · change ((before ++ x :: w :: after)[before.length]?).getD 0 = x
    have he : (before ++ x :: w :: after)[before.length]? =
        (x :: w :: after)[before.length - before.length]? :=
      List.getElem?_append_right (Nat.le_refl _)
    have hi : before.length - before.length = 0 := by omega
    exact congrArg (fun v : Option Nat => v.getD 0)
      (he.trans (congrArg (fun i : Nat => (x :: w :: after)[i]?) hi))
  · change ((before ++ x :: w :: after)[before.length + 1]?).getD 0 = w
    have he : (before ++ x :: w :: after)[before.length + 1]? =
        (x :: w :: after)[before.length + 1 - before.length]? :=
      List.getElem?_append_right (by omega)
    have hi : before.length + 1 - before.length = 1 := by omega
    exact congrArg (fun v : Option Nat => v.getD 0)
      (he.trans (congrArg (fun i : Nat => (x :: w :: after)[i]?) hi))

private theorem padded_source_pair (p r : State) (x w : Nat) :
    let X := paddedInputs p r x w
    let j := pairIndex p
    j + 1 < X.length ∧ wordColumn (mirror X) j = x ∧
      wordColumn (mirror X) (j + 1) = w := by
  let before : List Nat := [9,0,0,10,0,0] ++ prefixInputs p
  have hlen : before.length = pairIndex p := by
    simp only [before, pairIndex, List.length_append, List.length_cons,
      List.length_nil] <;> omega
  have hword : before ++ x :: w :: suffixInputs r = paddedInputs p r x w := by
    simp only [before, paddedInputs, List.append_assoc, List.cons_append,
      List.nil_append]
  have h := append_pair_columns before (suffixInputs r) x w
  have h' : pairIndex p + 1 < (paddedInputs p r x w).length ∧
      wordColumn (paddedInputs p r x w) (pairIndex p) = x ∧
      wordColumn (paddedInputs p r x w) (pairIndex p + 1) = w := by
    simpa only [hword, hlen] using h
  exact ⟨h'.1,
    (mirror_column_left _ _ (by omega)).trans h'.2.1,
    (mirror_column_left _ _ h'.1).trans h'.2.2⟩

private theorem padded_target_pair (p r : State) (y z : Symbol) :
    let S := paddedOutputs p r y z
    let j := pairIndex p
    j + 1 < S.length ∧
      wordColumn (mirror (S.map Fin.val)) j = y.val ∧
      wordColumn (mirror (S.map Fin.val)) (j + 1) = z.val := by
  let before : List Nat := [18,0,1,0,1,0] ++ (prefixOutputs p).map Fin.val
  have hp := prefix_lengths p
  have hlen : before.length = pairIndex p := by
    simp only [before, pairIndex, List.length_append, List.length_cons,
      List.length_nil, List.length_map] <;> omega
  have h18 : (18 : Symbol).val = 18 := rfl
  have h0 : (0 : Symbol).val = 0 := rfl
  have h1 : (1 : Symbol).val = 1 := rfl
  have hword : before ++ y.val :: z.val :: (suffixOutputs r).map Fin.val =
      (paddedOutputs p r y z).map Fin.val := by
    simp only [before, paddedOutputs, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      h18, h0, h1]
  have h := append_pair_columns before ((suffixOutputs r).map Fin.val) y.val z.val
  have h' : pairIndex p + 1 < (paddedOutputs p r y z).length ∧
      wordColumn ((paddedOutputs p r y z).map Fin.val) (pairIndex p) = y.val ∧
      wordColumn ((paddedOutputs p r y z).map Fin.val) (pairIndex p + 1) = z.val := by
    simpa only [hword, hlen, List.length_map] using h
  exact ⟨h'.1,
    (mirror_column_left _ _ (by simpa only [List.length_map] using
      (show pairIndex p < (paddedOutputs p r y z).length by omega))).trans h'.2.1,
    (mirror_column_left _ _ (by simpa only [List.length_map] using h'.1)).trans h'.2.2⟩

private theorem padded_source_markers (p r : State) (x w : Nat) :
    let X := paddedInputs p r x w
    8 ≤ X.length ∧ wordColumn (mirror X) 0 = 9 ∧
      wordColumn (mirror X) 3 = 10 := by
  have hlen : 8 ≤ (paddedInputs p r x w).length := by
    simp only [paddedInputs, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [mirror_column_head]
    simp [paddedInputs, List.append_assoc]
  · rw [mirror_column_left _ _ (by omega)]
    simp [paddedInputs, wordColumn, List.append_assoc]

private theorem padded_target_head (p r : State) (y z : Symbol) :
    wordColumn (mirror ((paddedOutputs p r y z).map Fin.val)) 0 = 18 := by
  rw [mirror_column_head, map_val_head]
  rfl

private theorem nextColumns_congr_zero (q Q : Nat → Nat) (L : Nat)
    (hrep : ∀ i, i < L → q i = Q i)
    (hc : carry q L = 0) (hC : carry Q L = 0)
    (i : Nat) (hi : i < L) : nextColumns q L i = nextColumns Q L i := by
  simp only [nextColumns, hc, hC, if_true, columnSum, reflected]
  rw [output_congr_upto q Q L hrep i hi,
    output_congr_upto q Q L hrep (L - 1 - i) (by omega)]

/-- The actual canonical digit representation retains the entire padded
source word and the entire emitted word, not merely two chosen values. -/
structure CanonicalPaddingWitness (p r : State) (x w : Nat) (y z : Symbol) where
  number : Nat
  digits : Nat → Nat
  positive : 0 < number
  canonical : Canonical number digits (mirror (paddedInputs p r x w)).length
  source_word : ∀ i, i < (mirror (paddedInputs p r x w)).length →
    columnSum digits (mirror (paddedInputs p r x w)).length i =
      wordColumn (mirror (paddedInputs p r x w)) i
  target_word : ∀ i, i < (mirror (paddedInputs p r x w)).length →
    nextColumns (columnSum digits (mirror (paddedInputs p r x w)).length)
      (mirror (paddedInputs p r x w)).length i =
        wordColumn (mirror ((paddedOutputs p r y z).map Fin.val)) i
  first_carry_zero : carry (columnSum digits (mirror (paddedInputs p r x w)).length)
    (mirror (paddedInputs p r x w)).length = 0
  next_nonnine : ∀ i, i < (mirror (paddedInputs p r x w)).length →
    nextColumns (columnSum digits (mirror (paddedInputs p r x w)).length)
      (mirror (paddedInputs p r x w)).length i ≠ 9
  next_grammar : LocalSmallGrammar
    (nextColumns (columnSum digits (mirror (paddedInputs p r x w)).length)
      (mirror (paddedInputs p r x w)).length)
    (mirror (paddedInputs p r x w)).length

/-- Every original shared-state local pair satisfying the nonnine reset
guard has a canonical realization of its fixed padding. All digit choices
come from the existing generic finite-word realization theorem. -/
theorem local_pair_canonical_padding {p q r : State} {x w : Nat} {y z : Symbol}
    (hx : Local y p q x) (hw : Local z q r w)
    (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (hsum : reduced y.val + reduced z.val ≤ 9) :
    Nonempty (CanonicalPaddingWitness p r x w y z) := by
  let X := paddedInputs p r x w
  let S := paddedOutputs p r y z
  let W := mirror X
  let V := mirror (S.map Fin.val)
  let Q := wordColumn W
  let L := W.length
  have hf : ActualFiber S X := realizes_actual S X (padded_realizes hx hw)
  have hmarkers := padded_source_markers p r x w
  change 8 ≤ X.length ∧ Q 0 = 9 ∧ Q 3 = 10 at hmarkers
  have hXmin := hmarkers.1
  have hL : L = 2 * X.length := by simp [L, W, mirror, Nat.two_mul]
  have hLpos : 0 < L := by omega
  have hVL : V.length = L := by
    simp only [V, L, W, mirror, List.length_append, List.length_reverse,
      List.length_map, hf.1]
  have hstep : Agent8.stepWord W = V := hf.2.2.2
  have hwidth : L = nextWidth Q L := by
    have hh := Agent1.Periodic.stepWord_length_nextWidth W
    change (Agent8.stepWord W).length = nextWidth Q L at hh
    rwa [hstep, hVL] at hh
  have hcQ : carry Q L = 0 := by
    by_cases hc : carry Q L = 0
    · exact hc
    · simp only [nextWidth, hc, if_false] at hwidth
      omega
  have hbound (i : Nat) (hi : i < L) : Q i ≤ 18 := by
    have hiW : i < W.length := hi
    have hm : W[i] ∈ W := List.getElem_mem hiW
    have hmX : W[i] ∈ X := by
      simpa only [W, mirror, List.mem_append, List.mem_reverse, or_self] using hm
    have hh := hf.2.1 (W[i]) hmX
    change (W[i]?).getD 0 ≤ 18
    rw [List.getElem?_eq_getElem hiW]
    change W[i] ≤ 18
    omega
  have hreverse : W.reverse = W := by simp [W, mirror, List.reverse_append]
  have hsym (i : Nat) (hi : i < L) : Q i = Q (L - 1 - i) := by
    have hh := List.getElem?_reverse (l := W) hi
    rw [hreverse] at hh
    exact congrArg (fun a : Option Nat => a.getD 0) hh
  have hcenter (i : Nat) (hi : i < L) (he : i = L - 1 - i) : Q i % 2 = 0 := by
    omega
  obtain ⟨n, d, hn, hcan, hrep⟩ := valid_word_realizable Q L hLpos
    (by rw [hmarkers.2.1]; decide) hbound hsym hcenter
  have hc : carry (columnSum d L) L = 0 :=
    (carry_congr_upto (columnSum d L) Q L hrep L (Nat.le_refl L)).trans hcQ
  have hnext (i : Nat) (hi : i < L) :
      nextColumns (columnSum d L) L i = wordColumn V i := by
    have hsi : i < (Agent8.stepWord W).length := by rwa [hstep, hVL]
    have ht := Agent1.Periodic.stepWord_getD_nextColumns W i hsi
    rw [hstep] at ht
    exact (nextColumns_congr_zero (columnSum d L) Q L hrep hc hcQ i hi).trans ht.symm
  have hg := padded_target_local_grammar hx hw hy hz hsum
  change (∀ i, i < V.length → wordColumn V i ≠ 9) ∧
    LocalSmallGrammar (wordColumn V) V.length at hg
  have hnon (i : Nat) (hi : i < L) : nextColumns (columnSum d L) L i ≠ 9 := by
    rw [hnext i hi]
    exact hg.1 i (by rwa [hVL])
  have hgrammar : LocalSmallGrammar (nextColumns (columnSum d L) L) L := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hnext 0 hLpos]
      exact hg.2.1
    · intro i hip hi _ _
      have hp : i - 1 < L := by omega
      rw [hnext (i - 1) hp, hnext i hi]
      exact hg.2.2.1 i hip (by rwa [hVL])
        (hg.1 (i - 1) (by rwa [hVL])) (hg.1 i (by rwa [hVL]))
    · intro i _ hi h9
      exact False.elim (hnon i (by omega) h9)
  exact ⟨⟨n, d, hn, hcan, hrep, hnext, hc, hnon, hgrammar⟩⟩

/-- The widths in this history are exactly L,L,L+1,L+1. -/
def FirstHitThree010 (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 1 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0 ∧
  ¬ Palindrome n ∧
  ¬ Palindrome (step n) ∧
  ¬ Palindrome (step (step n)) ∧
  Palindrome (step (step (step n)))

theorem canonical_padding_first_hit {p r : State} {x w : Nat} {y z : Symbol}
    (C : CanonicalPaddingWitness p r x w y z) :
    FirstHitThree010 C.number C.digits (mirror (paddedInputs p r x w)).length := by
  let L := (mirror (paddedInputs p r x w)).length
  let q0 := columnSum C.digits L
  let q1 := nextColumns q0 L
  have hmarkers := padded_source_markers p r x w
  have hXmin := hmarkers.1
  have hL : L = 2 * (paddedInputs p r x w).length := by
    simp [L, mirror, Nat.two_mul]
  have hLpos : 0 < L := C.canonical.1
  have houter : q0 0 = 9 := (C.source_word 0 hLpos).trans hmarkers.2.1
  have hhigh : ∃ i, i < L ∧ 10 ≤ q0 i := by
    have hi : 3 < L := by omega
    refine ⟨3, hi, ?_⟩
    have hten : q0 3 = 10 := (C.source_word 3 hi).trans hmarkers.2.2
    omega
  have hnext : q1 0 = 18 :=
    (C.target_word 0 hLpos).trans (padded_target_head p r y z)
  have ha0 : Admissible L q0 := canonical_admissible C.number C.digits L C.canonical
  have hc0 : carry q0 L = 0 := C.first_carry_zero
  have ha1 : Admissible L q1 := by
    simpa only [nextWidth, hc0, if_true] using admissible_next q0 L ha0
  have hc1 : carry q1 L = 1 :=
    OverflowNormalizationNine.outer_large_overflow q1 L ha1 (by omega)
  have hsmall : ∀ i, i < L + 1 → nextColumns q1 L i ≤ 9 :=
    (overflow_small_iff_local q1 L ha1 hc1).mpr C.next_grammar
  exact canonical_010_first_hit C.number C.digits L C.canonical
    houter C.first_carry_zero hhigh hnext hsmall

/-- Strong form: a specified original p-q-r pair remains at the explicit
positions j=6+length(prefixInputs p),j+1 in both physical coefficient words.
The same emitted y,z and every other padded column are retained. -/
theorem local_pair_first_hit_three {p q r : State} {x w : Nat} {y z : Symbol}
    (hx : Local y p q x) (hw : Local z q r w)
    (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (hsum : reduced y.val + reduced z.val ≤ 9) :
    ∃ n d,
      let L := (mirror (paddedInputs p r x w)).length
      let j := pairIndex p
      0 < n ∧ Canonical n d L ∧ L % 2 = 0 ∧ L ≤ 30 ∧ j + 1 < L ∧
      columnSum d L j = x ∧ columnSum d L (j + 1) = w ∧
      nextColumns (columnSum d L) L j = y.val ∧
      nextColumns (columnSum d L) L (j + 1) = z.val ∧
      (∀ i, i < L → nextColumns (columnSum d L) L i ≠ 9) ∧
      FirstHitThree010 n d L := by
  obtain ⟨C⟩ := local_pair_canonical_padding hx hw hy hz hsum
  let L := (mirror (paddedInputs p r x w)).length
  let j := pairIndex p
  have hL : L = 2 * (paddedInputs p r x w).length := by
    simp [L, mirror, Nat.two_mul]
  have hhalf := padded_half_length_le p r x w
  have heven : L % 2 = 0 := by omega
  have hbound : L ≤ 30 := by omega
  have hs := padded_source_pair p r x w
  have ht := padded_target_pair p r y z
  have hhalfPair : j + 1 < (paddedInputs p r x w).length := hs.1
  have hj : j + 1 < L := by
    omega
  have hj0 : j < L := by omega
  refine ⟨C.number, C.digits, C.positive, C.canonical, heven, hbound, hj, ?_, ?_,
    ?_, ?_, C.next_nonnine, canonical_padding_first_hit C⟩
  · exact (C.source_word j hj0).trans hs.2.1
  · exact (C.source_word (j + 1) hj).trans hs.2.2
  · exact (C.target_word j hj0).trans ht.2.1
  · exact (C.target_word (j + 1) hj).trans ht.2.2

/-- Every entry of the exact 233-pair local projection occurs in a positive
ordinary canonical integer of even width at most thirty, with globally
nonnine first-successor columns and its first palindrome at addition three.
The integer is freely constructed; orbit196 membership is not asserted. -/
theorem allowed_pair_first_hit_three (x w : Nat) (h : Allowed x w) :
    ∃ n d L j,
      0 < n ∧ Canonical n d L ∧ L % 2 = 0 ∧ L ≤ 30 ∧ j + 1 < L ∧
      columnSum d L j = x ∧ columnSum d L (j + 1) = w ∧
      (∀ i, i < L → nextColumns (columnSum d L) L i ≠ 9) ∧
      FirstHitThree010 n d L := by
  obtain ⟨p, q, r, y, z, hx, hw, hy, hz, hsum⟩ := (allowed_iff_realizes x w).mp h
  obtain ⟨n, d, hn, hcan, heven, hbound, hj, hleft, hright, _, _, hnon, hfirst⟩ :=
    local_pair_first_hit_three hx hw hy hz hsum
  exact ⟨n, d, (mirror (paddedInputs p r x w)).length, pairIndex p,
    hn, hcan, heven, hbound, hj, hleft, hright, hnon, hfirst⟩

#print axioms mirrored_reset_grammar
#print axioms padded_target_local_grammar
#print axioms local_pair_canonical_padding
#print axioms canonical_padding_first_hit
#print axioms local_pair_first_hit_three
#print axioms allowed_pair_first_hit_three

end Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding

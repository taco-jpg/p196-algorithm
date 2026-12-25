import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual
import P196.Direct196Nongrowth.FocusedTenIncomingDeepCases
import ThirdGrowthZeroSupport

/-!
SOURCE_ONLY_UNCOMPILED. Actual196 bridge for the unchanged finite
ThirdGrowthZeroSupport certificate. The original seventeen binders and fourteen
premises are retained. On U4 = U5 = 9 and U6 = 0, the SAME actual third
predecessor, its two successors, and the supplied current row give U7 in
{9,17,18}. No ancestor, age, width or growth hypothesis is added publicly.

The finite module has a recorded standalone Std compilation only. Its project
intake/replay/audit and the legacy accepted dependency union are separate pending
obligations; this file does not grant acceptance to an imported source.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth

open DecimalDigits FoldedDecimal Lychrel196
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open ThirdGrowthZeroSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem eight_ext (p q : Eight)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  rfl

private def readEight (q : Nat → Nat) : Eight :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7⟩

private theorem lowEight_actual (q : Nat → Nat) :
    lowEight (readEight q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7⟩ := by
  rfl

private theorem highEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highEight (readEight q) (carry q (L - 8)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs).2
  apply eight_ext <;> simp only [highEight, readEight, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem gEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readEight (nextColumns q L) = gEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs
    have he := folded_emission_overflow q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

private theorem readEight_congr
    (q r : Nat → Nat) (L : Nat) (hL : 8 ≤ L)
    (h : ∀ i, i < L → q i = r i) :
    readEight q = readEight r := by
  apply eight_ext
  · exact h 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL)
  · exact h 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL)
  · exact h 2 (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL)
  · exact h 3 (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL)
  · exact h 4 (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL)
  · exact h 5 (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL)
  · exact h 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL)
  · exact h 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL)

private theorem canonical_growing_read
    (n : Nat) (a b : Nat → Nat) (A B : Nat)
    (ha : Canonical n a A) (hb : Canonical (step n) b B)
    (hA : 8 ≤ A) (hg : carry (columnSum a A) A = 1) :
    readEight (columnSum b B) =
      gEight (readEight (columnSum a A)) (carry (columnSum a A) (A - 8)) := by
  have haAd : Admissible A (columnSum a A) :=
    NormalizationBridge.canonical_admissible n a A ha
  have hnext : Canonical (step n) (extended (columnSum a A) A) (A + 1) :=
    canonical_next_overflow n a A ha hg
  have hnextRow : nextColumns (columnSum a A) A =
      columnSum (extended (columnSum a A) A) (A + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  obtain ⟨_hwidth, hcolumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step n) (extended (columnSum a A) A) b (A + 1) B hnext hb
  have hedge : ∀ i, i < A + 1 →
      nextColumns (columnSum a A) A i = columnSum b B i := by
    intro i hi
    rw [hnextRow]
    exact hcolumns i hi
  have hread := readEight_congr (nextColumns (columnSum a A) A)
    (columnSum b B) (A + 1) (Nat.le_trans hA (Nat.le_succ A)) hedge
  exact hread.symm.trans
    (gEight_actual (columnSum a A) A hA haAd.2.2.2.1 hg)

private theorem actual_next_time (a b : Nat) (hab : a + 1 = b) :
    step (orbit 196 a) = orbit 196 b := by
  have h := LychrelCertificates.orbit_add 196 a 1
  rw [hab] at h
  change orbit (orbit 196 a) 1 = orbit 196 b
  exact h.symm

private theorem actual_palindrome_width
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t + 7))) : 27 ≤ L := by
  have hlate : ¬ t + 7 ≤ 100 := by
    intro hearly
    exact (no_palindrome_through_100 (t + 7) hearly) hpal
  obtain ⟨e, W, he, hlower, _hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hWL, _hcolumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) e d W L he hcan
  omega

private theorem three_growth_widths
    (F J K L : Nat) (hL : 27 ≤ L)
    (hJF : J = F + 1) (hKF : K = F + 2) (hLF : L = F + 3) :
    8 ≤ F ∧ 8 ≤ J ∧ 8 ≤ K := by
  omega

private theorem three_predecessor_times (t : Nat) (ht : 21 ≤ t) :
    (t - 3) + 1 = t - 2 ∧
    (t - 2) + 1 = t - 1 ∧
    (t - 1) + 1 = t := by
  omega

private def thirdPrefixes : List (List Nat) :=
  [[18,7,4,5,11,10],
   [18,16,13,5,2,1],
   [18,16,13,5,2,10],
   [18,16,13,5,11,10],
   [18,16,13,5,2,9]]

/-- Projection of the four already accepted literal history records.
This small membership check introduces no inverse census or orbit search. -/
private theorem focused_predecessor_prefix
    (z : List Nat) (options : List (List Nat)) (w : List Nat)
    (hcase : ([1,7,15,10,9,9], [10,6,9,1,17,10], z, options) ∈
      P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options) : w ∈ thirdPrefixes := by
  have checked :
      P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.focusedCases.all
        (fun item => decide
          (item.1 = [1,7,15,10,9,9] →
            item.2.2.2.all (fun v => decide (v ∈ thirdPrefixes)) = true)) = true := by
    decide
  have hrow := of_decide_eq_true ((List.all_eq_true.mp checked)
    ([1,7,15,10,9,9], [10,6,9,1,17,10], z, options) hcase)
  exact of_decide_eq_true ((List.all_eq_true.mp (hrow rfl)) w hw)

private theorem prefix_read
    (q : Nat → Nat) (a0 a1 a2 a3 a4 a5 : Nat)
    (hp : wordPrefix q 6 = [a0,a1,a2,a3,a4,a5]) :
    readEight q = ⟨a0,a1,a2,a3,a4,a5,q 6,q 7⟩ := by
  change [q 0,q 1,q 2,q 3,q 4,q 5] = [a0,a1,a2,a3,a4,a5] at hp
  have h0 := List.cons.inj hp
  have h1 := List.cons.inj h0.2
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  have h5 := List.cons.inj h4.2
  apply eight_ext
  · exact h0.1
  · exact h1.1
  · exact h2.1
  · exact h3.1
  · exact h4.1
  · exact h5.1
  · rfl
  · rfl

private theorem third_seed_read
    (q : Nat → Nat) (hp : wordPrefix q 6 ∈ thirdPrefixes) :
    ∃ i : Fin 5, readEight q = predecessor i.val (q 6) (q 7) := by
  simp only [thirdPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h0 | h1 | h2 | h3 | h4
  · refine ⟨⟨0, by decide⟩, ?_⟩
    exact prefix_read q 18 7 4 5 11 10 h0
  · refine ⟨⟨1, by decide⟩, ?_⟩
    exact prefix_read q 18 16 13 5 2 1 h1
  · refine ⟨⟨2, by decide⟩, ?_⟩
    exact prefix_read q 18 16 13 5 2 10 h2
  · refine ⟨⟨3, by decide⟩, ?_⟩
    exact prefix_read q 18 16 13 5 11 10 h3
  · refine ⟨⟨4, by decide⟩, ?_⟩
    exact prefix_read q 18 16 13 5 2 9 h4

theorem actual196_0001000_ten_ninth_zero_third_growth
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 9 →
    columnSum d L 6 = 0 →
    columnSum d L 7 = 9 ∨ columnSum d L 7 = 17 ∨ columnSum d L 7 = 18 := by
  intro hUfour hUfive hUsix
  have hLwide := actual_palindrome_width t d L hcan hpal
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_hQone, _hLfour, hUzero, hUone, hUtwo, _hthird⟩ := htwo
      exact ⟨hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨hUzero, hUone, hUtwo⟩ := hprefix
  have hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,9] := by
    change [columnSum d L 0, columnSum d L 1, columnSum d L 2,
      columnSum d L 3, columnSum d L 4, columnSum d L 5] = [1,7,15,10,9,9]
    rw [hUzero, hUone, hUtwo, hUthree, hUfour, hUfive]
  obtain ⟨_hCurrentWide, htime, _hUpper, _hLower,
      _e, f, j, k, _E, F, J, K, _he, hf, hj, hk,
      z, options, hselected, hhistory⟩ :=
    P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.actual196_history
      t d L hcan (Nat.le_trans (by decide : 6 ≤ 27) hLwide)
      [1,7,15,10,9,9] [10,6,9,1,17,10]
      [[9,16,11,9,7,3],[9,16,11,9,7,12]] (by decide) hcurrent
  obtain ⟨_hE, _hF, _hJ, _hK, _heZero, _hfZero,
      hfPrefix, _hjPrefix, _hkPrefix, _hEF, hJF, hKF, hLF,
      _hce, hcf, hcj, hck, _hBack⟩ := hhistory
  obtain ⟨hFeight, hJeight, hKeight⟩ :=
    three_growth_widths F J K L hLwide hJF hKF hLF
  obtain ⟨hfjTime, hjkTime, hkdTime⟩ := three_predecessor_times t htime
  have hfjStep := actual_next_time (t - 3) (t - 2) hfjTime
  have hjkStep := actual_next_time (t - 2) (t - 1) hjkTime
  have hkdStep := actual_next_time (t - 1) t hkdTime
  have hjNext : Canonical (step (orbit 196 (t - 3))) j J := by
    rw [hfjStep]
    exact hj
  have hkNext : Canonical (step (orbit 196 (t - 2))) k K := by
    rw [hjkStep]
    exact hk
  have hdNext : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hkdStep]
    exact hcan
  have hFad : Admissible F (columnSum f F) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f F hf
  have hJad : Admissible J (columnSum j J) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) j J hj
  have hKad : Admissible K (columnSum k K) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) k K hk
  let x : Fin 19 := ⟨columnSum f F 6, Nat.lt_succ_of_le
    (hFad.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hFeight))⟩
  let y : Fin 19 := ⟨columnSum f F 7, Nat.lt_succ_of_le
    (hFad.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hFeight))⟩
  let a : Fin 2 := ⟨carry (columnSum f F) (F - 8), Nat.lt_succ_of_le
    (carry_bounded (columnSum f F) F hFad.2.2.1 (F - 8) (Nat.sub_le F 8))⟩
  let b : Fin 2 := ⟨carry (columnSum j J) (J - 8), Nat.lt_succ_of_le
    (carry_bounded (columnSum j J) J hJad.2.2.1 (J - 8) (Nat.sub_le J 8))⟩
  let c : Fin 2 := ⟨carry (columnSum k K) (K - 8), Nat.lt_succ_of_le
    (carry_bounded (columnSum k K) K hKad.2.2.1 (K - 8) (Nat.sub_le K 8))⟩
  have hfChoices := focused_predecessor_prefix z options
    (wordPrefix (columnSum f F) 6) hselected hfPrefix
  obtain ⟨i, hFread⟩ := third_seed_read (columnSum f F) hfChoices
  change readEight (columnSum f F) = predecessor i.val x.val y.val at hFread
  have hJread : readEight (columnSum j J) =
      gEight (readEight (columnSum f F)) a.val :=
    canonical_growing_read (orbit 196 (t - 3)) f j F J hf hjNext hFeight hcf
  have hKread : readEight (columnSum k K) =
      gEight (readEight (columnSum j J)) b.val :=
    canonical_growing_read (orbit 196 (t - 2)) j k J K hj hkNext hJeight hcj
  have hUread : readEight (columnSum d L) =
      gEight (readEight (columnSum k K)) c.val :=
    canonical_growing_read (orbit 196 (t - 1)) k d K L hk hdNext hKeight hck
  have hModel : readEight (columnSum d L) =
      model i.val x.val y.val a.val b.val c.val := by
    change readEight (columnSum d L) =
      gEight (gEight (gEight (predecessor i.val x.val y.val) a.val) b.val) c.val
    rw [hUread, hKread, hJread, hFread]
  have hresult := ThirdGrowthZeroSupport.third_growth_zero_seventh
    i x y a b c
    (by rw [← hModel]; exact hUzero)
    (by rw [← hModel]; exact hUone)
    (by rw [← hModel]; exact hUtwo)
    (by rw [← hModel]; exact hUthree)
    (by rw [← hModel]; exact hUfour)
    (by rw [← hModel]; exact hUfive)
    (by rw [← hModel]; exact hUsix)
  rw [← hModel] at hresult
  exact hresult

#print axioms actual196_0001000_ten_ninth_zero_third_growth

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth

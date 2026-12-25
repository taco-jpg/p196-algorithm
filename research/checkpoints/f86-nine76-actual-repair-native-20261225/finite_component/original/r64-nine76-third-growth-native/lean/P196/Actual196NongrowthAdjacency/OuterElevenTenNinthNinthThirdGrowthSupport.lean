import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthJoint
import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth
import ThirdGrowthNinthSupport

/-!
SOURCE_ONLY_UNCOMPILED. A 76-triple necessary cover for the SAME actual196
U4=9,U5=9 branch under the unchanged seventeen binders and fourteen premises.
The public accepted history API supplies the SAME canonical rows at t-3,
t-2 and t-1. The original palindrome supplies the required active width.
No predecessor, age, width, carry, or realizability premise is added.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport
open DecimalDigits FoldedDecimal Lychrel196
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open ThirdGrowthZeroSupport ThirdGrowthNinthSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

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


private theorem ngEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readEight (nextColumns q L) = ngEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 7 + carry q (L - 8)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs hc


private def readNine (q : Nat → Nat) : Nine := ⟨readEight q, q 8⟩

private theorem nine_ext (p q : Nine)
    (hh : p.head = q.head) (h8 : p.c8 = q.c8) : p = q := by
  cases p
  cases q
  cases hh
  cases h8
  rfl

private theorem lowNext_actual (q : Nat → Nat) :
    lowNext (readEight q) = carry q 8 := by
  rfl

private theorem port_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    port (readNine q) (carry q (L - 9)) = carry q (L - 8) := by
  change (q 8 + carry q (L - 9)) / 10 = carry q (L - 8)
  symm
  simpa only [Nat.sub_sub, Nat.sub_zero] using
    (folded_carry_transition q L 8
      (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hs).2

private theorem gNine_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readNine (nextColumns q L) = gNine (readNine q) (carry q (L - 9)) := by
  apply nine_ext
  · change readEight (nextColumns q L) =
      gEight (readEight q) (port (readNine q) (carry q (L - 9)))
    rw [port_actual q L hL hs]
    exact gEight_actual q L (Nat.le_trans (by decide : 8 ≤ 9) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + lowNext (readEight q)) % 10 +
      (q 7 + port (readNine q) (carry q (L - 9))) % 10
    rw [lowNext_actual, port_actual q L hL hs]
    have hd := folded_delay_update q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hs
    have he := folded_emission_overflow q L 8
      (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

private theorem ngNine_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readNine (nextColumns q L) = ngNine (readNine q) (carry q (L - 9)) := by
  apply nine_ext
  · change readEight (nextColumns q L) =
      ngEight (readEight q) (port (readNine q) (carry q (L - 9)))
    rw [port_actual q L hL hs]
    exact ngEight_actual q L (Nat.le_trans (by decide : 8 ≤ 9) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + lowNext (readEight q)) % 10 + (q 8 + carry q (L - 9)) % 10
    rw [lowNext_actual]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hs hc

private theorem readNine_congr
    (q r : Nat → Nat) (L : Nat) (hL : 9 ≤ L)
    (h : ∀ i, i < L → q i = r i) : readNine q = readNine r := by
  apply nine_ext
  · exact readEight_congr q r L (Nat.le_trans (by decide : 8 ≤ 9) hL) h
  · exact h 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL)
private theorem canonical_growing_readNine
    (n : Nat) (a b : Nat → Nat) (A B : Nat)
    (ha : Canonical n a A) (hb : Canonical (step n) b B)
    (hA : 9 ≤ A) (hg : carry (columnSum a A) A = 1) :
    readNine (columnSum b B) =
      gNine (readNine (columnSum a A)) (carry (columnSum a A) (A - 9)) := by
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
  have hread := readNine_congr (nextColumns (columnSum a A) A)
    (columnSum b B) (A + 1) (Nat.le_trans hA (Nat.le_succ A)) hedge
  exact hread.symm.trans
    (gNine_actual (columnSum a A) A hA haAd.2.2.2.1 hg)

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
    9 ≤ F ∧ 9 ≤ J ∧ 9 ≤ K := by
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


private def grandPrefixes : List (List Nat) :=
  [[9,16,11,9,7,3],[9,16,11,9,7,12]]

private theorem focused_grand_prefix
    (z : List Nat) (options : List (List Nat))
    (hcase : ([1,7,15,10,9,9], [10,6,9,1,17,10], z, options) ∈
      P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.focusedCases) :
    z ∈ grandPrefixes := by
  have checked :
      P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.focusedCases.all
        (fun item => decide (item.1 = [1,7,15,10,9,9] →
          item.2.2.1 ∈ grandPrefixes)) = true := by
    decide
  have hrow := of_decide_eq_true ((List.all_eq_true.mp checked)
    ([1,7,15,10,9,9], [10,6,9,1,17,10], z, options) hcase)
  exact hrow rfl

private theorem prefix_readNine
    (q : Nat → Nat) (a0 a1 a2 a3 a4 a5 : Nat)
    (hp : wordPrefix q 6 = [a0,a1,a2,a3,a4,a5]) :
    readNine q = ⟨⟨a0,a1,a2,a3,a4,a5,q 6,q 7⟩,q 8⟩ := by
  apply nine_ext
  · exact prefix_read q a0 a1 a2 a3 a4 a5 hp
  · rfl

private theorem third_seed_readNine
    (q : Nat → Nat) (hp : wordPrefix q 6 ∈ thirdPrefixes) :
    ∃ i : Fin 5, readNine q = thirdSeed i.val (q 6) (q 7) (q 8) := by
  obtain ⟨i, hh⟩ := third_seed_read q hp
  refine ⟨i, ?_⟩
  apply nine_ext
  · exact hh
  · rfl

private theorem grand_seed_readNine
    (q : Nat → Nat) (hp : wordPrefix q 6 ∈ grandPrefixes) :
    ∃ j : Fin 2, readNine q = grandSeed j.val (q 6) (q 7) (q 8) := by
  simp only [grandPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h0 | h1
  · refine ⟨⟨0, by decide⟩, ?_⟩
    exact prefix_readNine q 9 16 11 9 7 3 h0
  · refine ⟨⟨1, by decide⟩, ?_⟩
    exact prefix_readNine q 9 16 11 9 7 12 h1

private theorem eighteen_and_zero_to_pairs (x y : Nat)
    (h : (x,y) ∈ [(0,9),(0,15),(0,16),(0,17),(0,18),(1,5),(1,6),(4,4),(4,7),(4,8),(4,9),(8,8),(8,9),(8,14),(8,15),(8,16),(8,17),(9,9)])
    (hz : x = 0 → y = 9 ∨ y = 17 ∨ y = 18) : (x,y) ∈ pairs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · rcases h0 with ⟨rfl,rfl⟩
    decide
  · rcases h1 with ⟨rfl,rfl⟩
    exact False.elim ((by decide : ¬ ((15 : Nat) = 9 ∨ 15 = 17 ∨ 15 = 18)) (hz rfl))
  · rcases h2 with ⟨rfl,rfl⟩
    exact False.elim ((by decide : ¬ ((16 : Nat) = 9 ∨ 16 = 17 ∨ 16 = 18)) (hz rfl))
  · rcases h3 with ⟨rfl,rfl⟩
    decide
  · rcases h4 with ⟨rfl,rfl⟩
    decide
  · rcases h5 with ⟨rfl,rfl⟩
    decide
  · rcases h6 with ⟨rfl,rfl⟩
    decide
  · rcases h7 with ⟨rfl,rfl⟩
    decide
  · rcases h8 with ⟨rfl,rfl⟩
    decide
  · rcases h9 with ⟨rfl,rfl⟩
    decide
  · rcases h10 with ⟨rfl,rfl⟩
    decide
  · rcases h11 with ⟨rfl,rfl⟩
    decide
  · rcases h12 with ⟨rfl,rfl⟩
    decide
  · rcases h13 with ⟨rfl,rfl⟩
    decide
  · rcases h14 with ⟨rfl,rfl⟩
    decide
  · rcases h15 with ⟨rfl,rfl⟩
    decide
  · rcases h16 with ⟨rfl,rfl⟩
    decide
  · rcases h17 with ⟨rfl,rfl⟩
    decide

private abbrev Grouped (x y z : Nat) : Prop :=
  (x = 0 ∧ y = 9 ∧ (z = 9 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17)) ∨
  (x = 0 ∧ y = 17 ∧ (z = 9 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17)) ∨
  (x = 0 ∧ y = 18 ∧ (z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18)) ∨
  (x = 1 ∧ y = 5 ∧ (z = 7 ∨ z = 8 ∨ z = 9)) ∨
  (x = 1 ∧ y = 6 ∧ (z = 10 ∨ z = 11)) ∨
  (x = 4 ∧ y = 4 ∧ (z = 9)) ∨
  (x = 4 ∧ y = 7 ∧ (z = 7 ∨ z = 8 ∨ z = 9)) ∨
  (x = 4 ∧ y = 8 ∧ (z = 9 ∨ z = 13 ∨ z = 14 ∨ z = 15)) ∨
  (x = 4 ∧ y = 9 ∧ (z = 7 ∨ z = 8 ∨ z = 9)) ∨
  (x = 8 ∧ y = 8 ∧ (z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 9)) ∨
  (x = 8 ∧ y = 9 ∧ (z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9)) ∨
  (x = 8 ∧ y = 14 ∧ (z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17)) ∨
  (x = 8 ∧ y = 15 ∧ (z = 9 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18)) ∨
  (x = 8 ∧ y = 16 ∧ (z = 14 ∨ z = 16 ∨ z = 17 ∨ z = 18)) ∨
  (x = 8 ∧ y = 17 ∧ (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 9)) ∨
  (x = 9 ∧ y = 9 ∧ (z = 4 ∨ z = 6 ∨ z = 8 ∨ z = 9))

private theorem grouped_of_joint (x y z : Nat)
    (h : (x,y,z) ∈ jointSupport) : Grouped x y z := by
  have checked : jointSupport.all
      (fun p => decide (Grouped p.1 p.2.1 p.2.2)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (x,y,z) h)

private theorem canonical_growth_three_small
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L + 1)) (L + 1) i ≤ 9 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  simpa only [hpost] using hsmall

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega


private theorem physical_future_read
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 9 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9) :
    ∃ a b c d e f : Fin 2,
      Small (futureModel (readNine U) a.val b.val c.val d.val e.val f.val) := by
  dbg_trace "P196_NINTH: physical_future_read:start"
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  let D := nextColumns C (L + 1)
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q U L) L hQad
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, B, h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hLg : 9 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let a : Fin 2 := ⟨carry U (L - 9), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 9), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 9)
      (Nat.sub_le (L + 1) 9))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 9), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 9)
      (Nat.sub_le (L + 1) 9))⟩

  have hTread := ngNine_actual U L hL hU.2.2.2.1 hcU
  change readNine (T U L) = ngNine (readNine U) a.val at hTread
  have hRread := ngNine_actual (T U L) L hL hT.2.2.2.1 hcT
  change readNine (R U L) = ngNine (readNine (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngNine_actual (R U L) L hL hR.2.2.2.1 hcR
  change readNine (Q U L) = ngNine (readNine (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gNine_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readNine B = gNine (readNine (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngNine_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readNine C = ngNine (readNine B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngNine_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readNine D = ngNine (readNine C) f.val at hDread
  rw [hCread] at hDread
  change readNine D =
    futureModel (readNine U) a.val b.val c.val d.val e.val f.val at hDread
  have hDsmall : Small (readNine D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 9) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 9) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 9) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 9) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 9) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 9) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hLg),
      hsmall 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hLg),
      hsmall 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hLg)⟩
  rw [hDread] at hDsmall
  exact ⟨a,b,c,d,e,f,hDsmall⟩
  dbg_trace "P196_NINTH: physical_future_read:end"

theorem actual196_0001000_ten_ninth_ninth_third_growth_support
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
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 9 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14 ∨ columnSum d L 8 = 15 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17)) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 17 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14 ∨ columnSum d L 8 = 15 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17)) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 18 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 14 ∨ columnSum d L 8 = 15 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17 ∨ columnSum d L 8 = 18)) ∨
    (columnSum d L 6 = 1 ∧ columnSum d L 7 = 5 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 1 ∧ columnSum d L 7 = 6 ∧ (columnSum d L 8 = 10 ∨ columnSum d L 8 = 11)) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 4 ∧ (columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 7 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 8 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14 ∨ columnSum d L 8 = 15)) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 9 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 8 ∧ (columnSum d L 8 = 2 ∨ columnSum d L 8 = 3 ∨ columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 9 ∧ (columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 14 ∧ (columnSum d L 8 = 14 ∨ columnSum d L 8 = 15 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 15 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 14 ∨ columnSum d L 8 = 15 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17 ∨ columnSum d L 8 = 18)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 16 ∧ (columnSum d L 8 = 14 ∨ columnSum d L 8 = 16 ∨ columnSum d L 8 = 17 ∨ columnSum d L 8 = 18)) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 17 ∧ (columnSum d L 8 = 0 ∨ columnSum d L 8 = 1 ∨ columnSum d L 8 = 2 ∨ columnSum d L 8 = 3 ∨ columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 9)) ∨
    (columnSum d L 6 = 9 ∧ columnSum d L 7 = 9 ∧ (columnSum d L 8 = 4 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9)) := by
  intro hUfour hUfive
  dbg_trace "P196_NINTH: actual_bridge:start"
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
      hfPrefix, hjPrefix, hkPrefix, _hEF, hJF, hKF, hLF,
      _hce, hcf, hcj, hck, _hBack⟩ := hhistory
  obtain ⟨hFnine, hJnine, hKnine⟩ :=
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
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hLnine : 9 ≤ L := Nat.le_trans (by decide : 9 ≤ 27) hLwide
  have hEighteen :=
    OuterElevenTenNinthNineEighthJoint.actual196_0001000_ten_ninth_nine_eighth_joint_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive
  have hZero :=
    OuterElevenTenNinthZeroThirdGrowth.actual196_0001000_ten_ninth_zero_third_growth
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive
  have hPairs : (columnSum d L 6,columnSum d L 7) ∈ pairs := by
    apply eighteen_and_zero_to_pairs
    · simpa only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using hEighteen
    · exact hZero
  have hfChoices := focused_predecessor_prefix z options
    (wordPrefix (columnSum f F) 6) hselected hfPrefix
  obtain ⟨i, hFseed⟩ := third_seed_readNine (columnSum f F) hfChoices
  have hjChoices : wordPrefix (columnSum j J) 6 ∈ grandPrefixes := by
    rw [hjPrefix]
    exact focused_grand_prefix z options hselected
  obtain ⟨jFamily, hJseed⟩ := grand_seed_readNine (columnSum j J) hjChoices
  have hKseed : readNine (columnSum k K) =
      immediateSeed (columnSum k K 6) (columnSum k K 7) (columnSum k K 8) :=
    prefix_readNine (columnSum k K) 10 6 9 1 17 10 hkPrefix
  dbg_trace "P196_NINTH: actual_bridge:history_seeds"
  let a : Fin 2 := ⟨carry (columnSum f F) (F - 9), Nat.lt_succ_of_le
    (carry_bounded (columnSum f F) F hFad.2.2.1 (F - 9) (Nat.sub_le F 9))⟩
  let b : Fin 2 := ⟨carry (columnSum j J) (J - 9), Nat.lt_succ_of_le
    (carry_bounded (columnSum j J) J hJad.2.2.1 (J - 9) (Nat.sub_le J 9))⟩
  let c : Fin 2 := ⟨carry (columnSum k K) (K - 9), Nat.lt_succ_of_le
    (carry_bounded (columnSum k K) K hKad.2.2.1 (K - 9) (Nat.sub_le K 9))⟩
  have hJread : readNine (columnSum j J) =
      gNine (readNine (columnSum f F)) a.val :=
    canonical_growing_readNine (orbit 196 (t - 3)) f j F J hf hjNext hFnine hcf
  have hKread : readNine (columnSum k K) =
      gNine (readNine (columnSum j J)) b.val :=
    canonical_growing_readNine (orbit 196 (t - 2)) j k J K hj hkNext hJnine hcj
  have hUread : readNine (columnSum d L) =
      gNine (readNine (columnSum k K)) c.val :=
    canonical_growing_readNine (orbit 196 (t - 1)) k d K L hk hdNext hKnine hck
  have hFbounds : columnSum f F 6 < 19 ∧ columnSum f F 7 < 19 ∧ columnSum f F 8 < 19 := by
    exact ⟨Nat.lt_succ_of_le (hFad.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hFnine)),
      Nat.lt_succ_of_le (hFad.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hFnine)),
      Nat.lt_succ_of_le (hFad.2.2.1 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hFnine))⟩
  have hJbounds : columnSum j J 6 < 19 ∧ columnSum j J 7 < 19 ∧ columnSum j J 8 < 19 := by
    exact ⟨Nat.lt_succ_of_le (hJad.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hJnine)),
      Nat.lt_succ_of_le (hJad.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hJnine)),
      Nat.lt_succ_of_le (hJad.2.2.1 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hJnine))⟩
  have hKbounds : columnSum k K 6 < 19 ∧ columnSum k K 7 < 19 ∧ columnSum k K 8 < 19 := by
    exact ⟨Nat.lt_succ_of_le (hKad.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hKnine)),
      Nat.lt_succ_of_le (hKad.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hKnine)),
      Nat.lt_succ_of_le (hKad.2.2.1 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hKnine))⟩
  have hUbound : columnSum d L 8 < 19 :=
    Nat.lt_succ_of_le (hUad.2.2.1 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hLnine))
  dbg_trace "P196_NINTH: actual_bridge:three_same_growths"
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  let n := orbit 196 t
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hsmall :
      ∀ i, i < L + 1 →
        nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
          (L + 1)) (L + 1) i ≤ 9 := by
    have h := canonical_growth_three_small
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
      hcanQ
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2)
      hpal7
    simpa only [← hQrow] using h
  obtain ⟨fa,fb,fc,fd,fe,ff,hFuture⟩ :=
    physical_future_read (columnSum d L) L hUad hLnine hcU hcT hcR hg h0 h1 hsmall
  dbg_trace "P196_NINTH: actual_bridge:six_same_future_edges"
  have hResult := ThirdGrowthNinthSupport.joint_support
    (readNine (columnSum f F)) (readNine (columnSum j J))
    (readNine (columnSum k K)) (readNine (columnSum d L))
    i jFamily a b c fa fb fc fd fe ff
    hFseed hJseed hKseed hFbounds hJbounds hKbounds hUbound hJread hKread hUread
    ⟨hUzero,hUone,hUtwo,hUthree,hUfour,hUfive⟩ hPairs hFuture
  exact grouped_of_joint (columnSum d L 6) (columnSum d L 7) (columnSum d L 8) hResult
  dbg_trace "P196_NINTH: actual_bridge:end"

#print axioms actual196_0001000_ten_ninth_ninth_third_growth_support
end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport

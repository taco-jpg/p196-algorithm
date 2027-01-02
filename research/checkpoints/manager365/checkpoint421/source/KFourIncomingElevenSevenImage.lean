import P196.Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo
import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry

/-!
The SAME actual t-7 row preceding the retained t-6 head14/0/18 row.
Only the generic canonical_fourteen_image interface is consumed; no
count-zero, C12, selector, or arbitrary-row premise is imported.
All original ordinary/reflected quotient cuts are retained.
SOURCE_ONLY_UNCOMPILED; no native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingElevenSevenImage

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier

set_option autoImplicit false
set_option Elab.async false

structure SevenZeroNinePreviousAt
    (t K : Nat) (p u : Nat → Nat) : Prop where
  canonical : Canonical (orbit 196 (t - 7)) u K
  step : Lychrel196.step (orbit 196 (t - 7)) = orbit 196 (t - 6)
  incoming : SameIncomingDigits u p K K
  flat : carry (columnSum u K) K = 0
  head : columnSum u K 0 = 7
  second : columnSum u K 1 = 0
  third : columnSum u K 2 = 9
  ordinary : carry (columnSum u K) 1 = 0 ∧
    carry (columnSum u K) 2 = 0 ∧ carry (columnSum u K) 3 = 0
  reflected : carry (columnSum u K) (K - 1) = 0 ∧
    carry (columnSum u K) (K - 2) = 0 ∧
    carry (columnSum u K) (K - 3) = 0
  target_outer_digits : p 0 = 7 ∧ p (K - 1) = 7

/-- Original positivity supplies the actual predecessor internally.
The second and third paired cells force every stated cut; coefficient9
is retained with its actual 0/0 ports rather than an independent alias. -/
theorem actual_seven_zero_nine_previous
    (t K : Nat) (p : Nat → Nat) (time : 110 ≤ t)
    (canonical : Canonical (orbit 196 (t - 6)) p K)
    (room : 3 ≤ K)
    (head : columnSum p K 0 = 14)
    (second : columnSum p K 1 = 0)
    (third : columnSum p K 2 = 18) :
    ∃ u : Nat → Nat, SevenZeroNinePreviousAt t K p u := by
  obtain ⟨u, J, before⟩ := canonical_exists (orbit 196 (t - 7))
    (orbit_positive 196 (by decide) (t - 7))
  have stepEquation : Lychrel196.step (orbit 196 (t - 7)) =
      orbit 196 (t - 6) := by
    calc
      Lychrel196.step (orbit 196 (t - 7)) = orbit 196 (t - 7 + 1) := rfl
      _ = orbit 196 (t - 6) := by rw [show t - 7 + 1 = t - 6 by omega]
  obtain ⟨edge, sameWidth, flat, headSeven, farZero, units, leading⟩ :=
    canonical_fourteen_image
      (orbit 196 (t - 7)) (orbit 196 (t - 6)) J K u p
      before canonical stepEquation head
  subst J
  let q := columnSum u K
  have admissible : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ before
  have qHead : q 0 = 7 := headSeven
  have highOne : carry q (K - 1) = 0 := farZero
  have lowOne : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [qHead]
  have indexOne : K - 1 - 1 = K - 2 := by omega
  have firstCell := folded_carry_transition q K 1 (by omega)
    admissible.2.2.2.1
  have firstOrdinary := firstCell.1
  have firstReflected := firstCell.2
  rw [indexOne, highOne] at firstReflected
  have firstBit := edge.carry_bounds (K - 2) (by omega)
  have firstMap : nextColumns q K 1 = 0 :=
    (edge.columns 1 (by omega)).trans second
  have firstEmission := next_column_no_overflow q K 1 (by omega)
    admissible.2.2.2.1 flat
  rw [indexOne, firstMap, highOne, lowOne] at firstEmission
  have qZero : q 1 = 0 := by omega
  have lowTwo : carry q 2 = 0 := by omega
  have highTwo : carry q (K - 2) = 0 := by omega
  have indexTwo : K - 1 - 2 = K - 3 := by omega
  have secondCell := folded_carry_transition q K 2 (by omega)
    admissible.2.2.2.1
  have secondOrdinary := secondCell.1
  have secondReflected := secondCell.2
  rw [indexTwo, highTwo] at secondReflected
  have secondBit := edge.carry_bounds (K - 3) (by omega)
  have secondMap : nextColumns q K 2 = 18 :=
    (edge.columns 2 (by omega)).trans third
  have secondEmission := next_column_no_overflow q K 2 (by omega)
    admissible.2.2.2.1 flat
  rw [indexTwo, secondMap, highTwo, lowTwo] at secondEmission
  have qNine : q 2 = 9 := by omega
  have lowThree : carry q 3 = 0 := by omega
  have highThree : carry q (K - 3) = 0 := by omega
  exact ⟨u, {
    canonical := before
    step := stepEquation
    incoming := edge
    flat := flat
    head := headSeven
    second := qZero
    third := qNine
    ordinary := ⟨lowOne, lowTwo, lowThree⟩
    reflected := ⟨highOne, highTwo, highThree⟩
    target_outer_digits := ⟨units, leading⟩ }⟩


structure ThreeTenPreviousAt
    (t K : Nat) (u v : Nat → Nat) : Prop where
  canonical : Canonical (orbit 196 (t - 8)) v K
  step : Lychrel196.step (orbit 196 (t - 8)) = orbit 196 (t - 7)
  incoming : SameIncomingDigits v u K K
  flat : carry (columnSum v K) K = 0
  head : columnSum v K 0 = 3
  second : columnSum v K 1 = 10
  ordinary : carry (columnSum v K) 1 = 0 ∧
    carry (columnSum v K) 2 = 1
  reflected : carry (columnSum v K) (K - 1) = 1 ∧
    carry (columnSum v K) (K - 2) = 0 ∧
    carry (columnSum v K) (K - 3) = 0
  third :
    (columnSum v K 2 = 4 ∧ carry (columnSum v K) 3 = 0) ∨
    (columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1)

/-- This is specific to the actual7/0/9 image. The generic growing-head7
mode would make the SAME target second coefficient at least6, so it
cannot supply the retained zero. Both flat third4/9 modes remain. -/
theorem actual_three_ten_previous
    (t K : Nat) (p u : Nat → Nat) (time : 110 ≤ t)
    (room : 3 ≤ K) (held : SevenZeroNinePreviousAt t K p u) :
    SevenZeroNinePreviousAt t K p u ∧
      ∃ v : Nat → Nat, ThreeTenPreviousAt t K u v := by
  refine ⟨held, ?_⟩
  obtain ⟨v, J, before⟩ := canonical_exists (orbit 196 (t - 8))
    (orbit_positive 196 (by decide) (t - 8))
  have stepEquation : Lychrel196.step (orbit 196 (t - 8)) =
      orbit 196 (t - 7) := by
    calc
      Lychrel196.step (orbit 196 (t - 8)) = orbit 196 (t - 8 + 1) := rfl
      _ = orbit 196 (t - 7) := by rw [show t - 8 + 1 = t - 7 by omega]
  have edge := canonical_step_digits
    (orbit 196 (t - 8)) (orbit 196 (t - 7)) J K v u
    before held.canonical stepEquation
  rcases edge.digits with ⟨flat, sameWidth, _digits⟩ |
    ⟨growing, grownWidth, digits⟩
  · subst J
    let q := columnSum v K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowZero : carry q 0 = 0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega)
      admissible.2.2.2.1
    have headOrdinary := headCell.1
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K - 1) (by omega)
    have headMap : nextColumns q K 0 = 7 :=
      (edge.columns 0 (by omega)).trans held.head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap, flat, lowZero] at headEmission
    have headThree : q 0 = 3 := by omega
    have lowOne : carry q 1 = 0 := by omega
    have highOne : carry q (K - 1) = 1 := by omega
    have indexOne : K - 1 - 1 = K - 2 := by omega
    have firstCell := folded_carry_transition q K 1 (by omega)
      admissible.2.2.2.1
    have firstOrdinary := firstCell.1
    have firstReflected := firstCell.2
    rw [indexOne, highOne] at firstReflected
    have firstBit := edge.carry_bounds (K - 2) (by omega)
    have firstBound := admissible.2.2.1 1 (by omega)
    have firstMap : nextColumns q K 1 = 0 :=
      (edge.columns 1 (by omega)).trans held.second
    have firstEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [indexOne, firstMap, highOne, lowOne] at firstEmission
    have secondTen : q 1 = 10 := by omega
    have lowTwo : carry q 2 = 1 := by omega
    have highTwo : carry q (K - 2) = 0 := by omega
    have indexTwo : K - 1 - 2 = K - 3 := by omega
    have secondCell := folded_carry_transition q K 2 (by omega)
      admissible.2.2.2.1
    have secondOrdinary := secondCell.1
    have secondReflected := secondCell.2
    rw [indexTwo, highTwo] at secondReflected
    have secondBit := edge.carry_bounds (K - 3) (by omega)
    have secondMap : nextColumns q K 2 = 9 :=
      (edge.columns 2 (by omega)).trans held.third
    have secondEmission := next_column_no_overflow q K 2 (by omega)
      admissible.2.2.2.1 flat
    rw [indexTwo, secondMap, highTwo, lowTwo] at secondEmission
    have highThree : carry q (K - 3) = 0 := by omega
    have modes : (q 2 = 4 ∧ carry q 3 = 0) ∨
        (q 2 = 9 ∧ carry q 3 = 1) := by omega
    exact ⟨v, {
      canonical := before
      step := stepEquation
      incoming := edge
      flat := flat
      head := headThree
      second := secondTen
      ordinary := ⟨lowOne, lowTwo⟩
      reflected := ⟨highOne, highTwo, highThree⟩
      third := modes }⟩
  · subst K
    let q := columnSum v J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0 < J := before.1
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J = 1 := by
      simp only [extended, Nat.lt_irrefl, if_false, growing]
    rw [actualOne] at leading
    have unitsOutput : DecimalDigits.output q 0 = u 0 := by
      simpa only [extended, positive, if_true] using units
    change (q 0 + 0) % 10 = u 0 at unitsOutput
    have targetHead : u 0 + u J = 7 := by
      simpa only [columnSum, reflected, Nat.add_sub_cancel, Nat.sub_zero] using held.head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J - 1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have headSixteen : q 0 = 16 := by omega
    have secondMap : nextColumns q J 1 = 0 :=
      (edge.columns 1 (by omega)).trans held.second
    have emitted := RunAncestry.next_overflow_pos q J 1 admissible growing
      (by decide) (by omega)
    simp only [Nat.reduceSub] at emitted
    rw [secondMap, headSixteen] at emitted
    omega


/-- Literal whole result of the selected original16 parent endpoint. -/
def IncomingElevenThirdTwoResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  IncomingElevenForwardResidualAt t L W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h p : Nat → Nat) (U K : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h ∧
        LargeSecondEarlierAt t U h p K ∧
        (columnSum g W 1 = 11 →
          IncomingElevenGrowingThirdTwoAt t L W U K d e g h p))

/-- The one authorized original-tree lookup survives. It is not an
exclusion or a replacement for the actual late-prefix supplier. -/
theorem seven_zero_nine_lookup :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [7, 0, 9]) = some 0 := by
  rfl

structure IncomingElevenSevenEarlierAt
    (t L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  original : IncomingElevenGrowingThirdTwoAt t L W U K d e g h p
  growing : carry (columnSum p K) K = 1 →
    ∃ u v : Nat → Nat,
      SevenZeroNinePreviousAt t K p u ∧
      ThreeTenPreviousAt t K u v ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum v K) 3)

/-- Both newly supplied rows belong to the unchanged original orbit.
The flat2/12 sibling remains in the whole record and the new ancestry
is invoked only under the existing actual growing-earlier mode. -/
theorem actual_incoming_eleven_seven_earlier
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (time : 110 ≤ t)
    (known : IncomingElevenGrowingThirdTwoAt t L W U K d e g h p) :
    IncomingElevenGrowingThirdTwoAt t L W U K d e g h p ∧
      IncomingElevenSevenEarlierAt t L W U K d e g h p := by
  refine ⟨known, { original := known, growing := ?_ }⟩
  intro endOne
  have sourceFields :
      columnSum p K 0 = 14 ∧ columnSum p K 1 = 0 ∧
        columnSum p K 2 = 18 := by
    rcases known.forward.remaining with flat | grown
    · have endZero := flat.2.1
      omega
    · obtain ⟨_width, _ending, head, second, third,
        _low1, _low2, _low3, _high1, _high2, _hNine⟩ := grown
      exact ⟨head, second, third⟩
  have room : 3 ≤ K := by
    have supplied := known.forward.previous.room
    omega
  obtain ⟨u, image⟩ := actual_seven_zero_nine_previous
    t K p time known.forward.previous.canonical room
    sourceFields.1 sourceFields.2.1 sourceFields.2.2
  obtain ⟨_sameImage, v, earlier⟩ :=
    actual_three_ten_previous t K p u time room image
  have uMember := Direct196Overflow.ForwardPrefix.late_prefix_mem
    (t - 7) K u image.canonical (by omega)
  have vMember := Direct196Overflow.ForwardPrefix.late_prefix_mem
    (t - 8) K v earlier.canonical (by omega)
  exact ⟨u, v, image, earlier, uMember.2, vMember.2⟩

/-- Whole original16 result first; no new caller hypothesis. Incoming10,
small0/1/2/9, flat2/12 and both earlier-third alternatives are retained. -/
theorem refine_supplied_kfour_incoming_eleven_seven_earlier
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g) :
    IncomingElevenThirdTwoResidualAt t L W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h p : Nat → Nat) (U K : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h ∧
        LargeSecondEarlierAt t U h p K ∧
        (columnSum g W 1 = 11 →
          IncomingElevenSevenEarlierAt t L W U K d e g h p)) := by
  have whole : IncomingElevenThirdTwoResidualAt t L W d e g :=
    refine_supplied_kfour_incoming_eleven_growing_third_two
      t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous, refined⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact (actual_incoming_eleven_seven_earlier
      t L W U K d e g h p ht (refined eleven)).2

#print axioms SevenZeroNinePreviousAt
#print axioms actual_seven_zero_nine_previous
#print axioms ThreeTenPreviousAt
#print axioms actual_three_ten_previous

#print axioms IncomingElevenThirdTwoResidualAt
#print axioms seven_zero_nine_lookup
#print axioms IncomingElevenSevenEarlierAt
#print axioms actual_incoming_eleven_seven_earlier
#print axioms refine_supplied_kfour_incoming_eleven_seven_earlier

end Direct196Nongrowth.KFourIncomingElevenSevenImage

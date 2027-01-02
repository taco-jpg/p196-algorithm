import P196.Direct196Nongrowth.KFourIncomingElevenThirdNine

/-!
The SAME actual third9 row has a genuinely growing predecessor.
The flat head1/second15 alternative is excluded by the existing actual
outer-one bound. Every surviving second/third carry correlation is
retained; this is not an incoming11 or full-G_K4 exclusion.
SOURCE_ONLY_UNCOMPILED. The inherited 6fa installed import/provider
binding remains explicitly UNBOUND. No native execution or new lookup.
-/
namespace Direct196Nongrowth.KFourIncomingElevenTwelveHistory

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenThirdNine

set_option autoImplicit false
set_option Elab.async false

structure TwelveSevenSixteenPreviousAt
    (t K : Nat) (v w : Nat → Nat) (J : Nat) : Prop where
  canonical : Canonical (orbit 196 (t - 9)) w J
  numeric_edge : Lychrel196.step (orbit 196 (t - 9)) = orbit 196 (t - 8)
  same_digits : SameIncomingDigits w v J K
  admissible : Admissible J (columnSum w J)
  width : K = J + 1
  room : 3 ≤ J
  ending : carry (columnSum w J) J = 1
  head : columnSum w J 0 = 12
  ordinary_one : carry (columnSum w J) 1 = 1
  second :
    (columnSum w J 1 = 7 ∧ carry (columnSum w J) (J - 1) = 0 ∧
      carry (columnSum w J) 2 = 0) ∨
    (columnSum w J 1 = 16 ∧ carry (columnSum w J) (J - 1) = 1 ∧
      carry (columnSum w J) 2 = 1)
  third :
    (columnSum w J 2 = 2 ∧ carry (columnSum w J) 3 = 0 ∧
      carry (columnSum w J) (J - 2) = 0) ∨
    (columnSum w J 2 = 11 ∧ carry (columnSum w J) 3 = 1 ∧
      carry (columnSum w J) (J - 2) = 1)

/-- All predecessor modes are obtained from the original actual digit
map at t-9. Positivity and both cell domains precede every map use. -/
theorem actual_three_ten_nine_previous
    (t K : Nat) (v : Nat → Nat) (time : 110 ≤ t)
    (canonical : Canonical (orbit 196 (t - 8)) v K)
    (room : 4 ≤ K)
    (head : columnSum v K 0 = 3)
    (second : columnSum v K 1 = 10)
    (third : columnSum v K 2 = 9) :
    ∃ (w : Nat → Nat) (J : Nat), TwelveSevenSixteenPreviousAt t K v w J := by
  obtain ⟨w, J, before⟩ := canonical_exists (orbit 196 (t - 9))
    (orbit_positive 196 (by decide) (t - 9))
  have stepEquation : Lychrel196.step (orbit 196 (t - 9)) =
      orbit 196 (t - 8) := by
    calc
      Lychrel196.step (orbit 196 (t - 9)) = orbit 196 (t - 9 + 1) := rfl
      _ = orbit 196 (t - 8) := by rw [show t - 9 + 1 = t - 8 by omega]
  have edge := canonical_step_digits
    (orbit 196 (t - 9)) (orbit 196 (t - 8)) J K w v
    before canonical stepEquation
  rcases edge.digits with ⟨flat, sameWidth, _digits⟩ |
    ⟨growing, grownWidth, digits⟩
  · subst J
    let q := columnSum w K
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
    have headMap : nextColumns q K 0 = 3 :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap, flat, lowZero] at headEmission
    have headOne : q 0 = 1 := by omega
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
    have firstMap : nextColumns q K 1 = 10 :=
      (edge.columns 1 (by omega)).trans second
    have firstEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [indexOne, firstMap, highOne, lowOne] at firstEmission
    have secondFifteen : q 1 = 15 := by omega
    have actualBound :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (t - 9) w K before headOne
    have incompatible : q 1 ≤ 10 := actualBound.1
    omega
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0 < J := before.1
    have firstRoom : 1 < J := by omega
    have secondRoom : 2 < J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J = 1 := by
      simp only [extended, Nat.lt_irrefl, if_false, growing]
    rw [actualOne] at leading
    have unitsOutput : DecimalDigits.output q 0 = v 0 := by
      simpa only [extended, positive, if_true] using units
    change (q 0 + 0) % 10 = v 0 at unitsOutput
    have targetHead : v 0 + v J = 3 := by
      simpa only [columnSum, reflected, Nat.add_sub_cancel, Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J - 1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have headTwelve : q 0 = 12 := by omega
    have lowOne : carry q 1 = 1 := by
      change (q 0 + 0) / 10 = 1
      rw [headTwelve]
    have indexOne : J - 1 - 1 = J - 2 := by omega
    have firstCell := folded_carry_transition q J 1 firstRoom
      admissible.2.2.2.1
    have firstOrdinary := firstCell.1
    have firstReflected := firstCell.2
    rw [indexOne] at firstReflected
    have firstBit := edge.carry_bounds (J - 2) (by omega)
    have firstBound := admissible.2.2.1 1 firstRoom
    have firstMap : nextColumns q J 1 = 10 :=
      (edge.columns 1 (by omega)).trans second
    have firstEmission := RunAncestry.next_overflow_pos q J 1
      admissible growing (by decide) firstRoom
    simp only [Nat.reduceSub] at firstEmission
    rw [firstMap, headTwelve, lowOne] at firstEmission
    have secondModes :
        (q 1 = 7 ∧ carry q (J - 1) = 0 ∧ carry q 2 = 0) ∨
        (q 1 = 16 ∧ carry q (J - 1) = 1 ∧ carry q 2 = 1) := by
      omega
    have indexTwo : J - 1 - 2 = J - 3 := by omega
    have thirdCell := folded_carry_transition q J 2 secondRoom
      admissible.2.2.2.1
    have thirdOrdinary := thirdCell.1
    have thirdReflected := thirdCell.2
    rw [indexTwo] at thirdReflected
    have thirdBit := edge.carry_bounds (J - 3) (by omega)
    have thirdBound := admissible.2.2.1 2 secondRoom
    have thirdMap : nextColumns q J 2 = 9 :=
      (edge.columns 2 (by omega)).trans third
    have thirdEmission := RunAncestry.next_overflow_pos q J 2
      admissible growing (by decide) secondRoom
    simp only [Nat.reduceSub] at thirdEmission
    rw [thirdMap] at thirdEmission
    have thirdModes :
        (q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (J - 2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (J - 2) = 1) := by
      rcases secondModes with seven | sixteen
      · rw [seven.1, seven.2.2] at thirdEmission
        omega
      · rw [sixteen.1, sixteen.2.2] at thirdEmission
        omega
    exact ⟨w, J, {
      canonical := before
      numeric_edge := stepEquation
      same_digits := edge
      admissible := admissible
      width := rfl
      room := by omega
      ending := growing
      head := headTwelve
      ordinary_one := lowOne
      second := secondModes
      third := thirdModes }⟩

/-- The complete selected original16 result, before any new refinement. -/
def IncomingElevenThirdNineResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  IncomingElevenSevenResidualAt t L W d e g ∧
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
          IncomingElevenThirdNineAt t L W U K d e g h p))

/-- The original record and SAME u/v witnesses are retained. The only
new row is their actual t-9 predecessor obtained from the original map. -/
structure IncomingElevenTwelveHistoryAt
    (t L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  original : IncomingElevenThirdNineAt t L W U K d e g h p
  growing : carry (columnSum p K) K = 1 →
    ∃ (u v w : Nat → Nat) (J : Nat),
      SevenZeroNinePreviousAt t K p u ∧
      ThreeTenPreviousAt t K u v ∧
      columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
      TwelveSevenSixteenPreviousAt t K v w J

theorem actual_incoming_eleven_twelve_history
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (time : 110 ≤ t)
    (held : IncomingElevenThirdNineAt t L W U K d e g h p) :
    IncomingElevenThirdNineAt t L W U K d e g h p ∧
      IncomingElevenTwelveHistoryAt t L W U K d e g h p := by
  refine ⟨held, { original := held, growing := ?_ }⟩
  intro endOne
  obtain ⟨u, v, image, previous, thirdNine, ordinaryThree, uMember, vMember⟩ :=
    held.growing endOne
  have room : 4 ≤ K := held.original.original.forward.previous.room
  obtain ⟨w, J, earlier⟩ := actual_three_ten_nine_previous
    t K v time previous.canonical room previous.head previous.second thirdNine
  exact ⟨u, v, w, J, image, previous, thirdNine, ordinaryThree,
    uMember, vMember, earlier⟩

/-- All original sixteen inputs and every sibling arm remain literal.
Only the incoming11/growing-earlier branch receives the new actual map. -/
theorem refine_supplied_kfour_incoming_eleven_twelve_history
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
    IncomingElevenThirdNineResidualAt t L W d e g ∧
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
          IncomingElevenTwelveHistoryAt t L W U K d e g h p)) := by
  have whole : IncomingElevenThirdNineResidualAt t L W d e g :=
    refine_supplied_kfour_incoming_eleven_third_nine
      t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous, refined⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact (actual_incoming_eleven_twelve_history
      t L W U K d e g h p ht (refined eleven)).2

#print axioms TwelveSevenSixteenPreviousAt
#print axioms actual_three_ten_nine_previous
#print axioms IncomingElevenThirdNineResidualAt
#print axioms IncomingElevenTwelveHistoryAt
#print axioms actual_incoming_eleven_twelve_history
#print axioms refine_supplied_kfour_incoming_eleven_twelve_history

end Direct196Nongrowth.KFourIncomingElevenTwelveHistory

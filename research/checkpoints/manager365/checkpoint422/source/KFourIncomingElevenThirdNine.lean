import P196.Direct196Nongrowth.KFourIncomingElevenSevenImage
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SAME actual three/ten predecessor: its third4 mode is impossible.
The flat preceding mode is excluded by the existing actual outer-one
second-column bound. The growing mode contradicts the SAME third4
through its actual reflected second digit. No prefix lookup is added.
SOURCE_ONLY_UNCOMPILED; no native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingElevenThirdNine

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourIncomingElevenSevenImage

set_option autoImplicit false
set_option Elab.async false

private theorem actual_three_ten_four_impossible
    (t K : Nat) (v : Nat → Nat) (time : 110 ≤ t)
    (canonical : Canonical (orbit 196 (t - 8)) v K)
    (room : 4 ≤ K)
    (head : columnSum v K 0 = 3)
    (second : columnSum v K 1 = 10)
    (third : columnSum v K 2 = 4) : False := by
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
    have thirdMap : nextColumns q J 2 = 4 :=
      (edge.columns 2 (by omega)).trans third
    have thirdEmission := RunAncestry.next_overflow_pos q J 2
      admissible growing (by decide) secondRoom
    simp only [Nat.reduceSub] at thirdEmission
    rw [thirdMap] at thirdEmission
    rcases secondModes with seven | sixteen
    · rw [seven.1] at thirdEmission
      omega
    · rw [sixteen.1] at thirdEmission
      omega

/-- The supplied actual record stays first. Only its third4 alternative
is removed; the third9 ordinary carry1 and all reflected cuts survive. -/
theorem actual_three_ten_third_nine
    (t K : Nat) (u v : Nat → Nat) (time : 110 ≤ t)
    (room : 4 ≤ K) (held : ThreeTenPreviousAt t K u v) :
    ThreeTenPreviousAt t K u v ∧
      columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 := by
  refine ⟨held, ?_⟩
  rcases held.third with four | nine
  · exact False.elim (actual_three_ten_four_impossible
      t K v time held.canonical room held.head held.second four.1)
  · exact nine


/-- Complete literal result of the selected original16 parent. -/
def IncomingElevenSevenResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
          IncomingElevenSevenEarlierAt t L W U K d e g h p))

structure IncomingElevenThirdNineAt
    (t L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  original : IncomingElevenSevenEarlierAt t L W U K d e g h p
  growing : carry (columnSum p K) K = 1 →
    ∃ u v : Nat → Nat,
      SevenZeroNinePreviousAt t K p u ∧
      ThreeTenPreviousAt t K u v ∧
      columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset
        (SevenColumnProjection.wordPrefix (columnSum v K) 3)

/-- The SAME existing u/v witnesses are consumed once. Original room
comes from the retained t-6 predecessor; no new raw caller guard. -/
theorem actual_incoming_eleven_third_nine
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (time : 110 ≤ t)
    (held : IncomingElevenSevenEarlierAt t L W U K d e g h p) :
    IncomingElevenSevenEarlierAt t L W U K d e g h p ∧
      IncomingElevenThirdNineAt t L W U K d e g h p := by
  refine ⟨held, { original := held, growing := ?_ }⟩
  intro endOne
  obtain ⟨u, v, image, previous, uMember, vMember⟩ := held.growing endOne
  have room : 4 ≤ K := held.original.forward.previous.room
  have refined := actual_three_ten_third_nine t K u v time room previous
  exact ⟨u, v, image, refined.1, refined.2.1, refined.2.2, uMember, vMember⟩

/-- Whole original16 result first. Only the actual growing-earlier
incoming11 branch is refined; all other original selectors remain. -/
theorem refine_supplied_kfour_incoming_eleven_third_nine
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
          IncomingElevenThirdNineAt t L W U K d e g h p)) := by
  have whole : IncomingElevenSevenResidualAt t L W d e g :=
    refine_supplied_kfour_incoming_eleven_seven_earlier
      t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous, refined⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact (actual_incoming_eleven_third_nine
      t L W U K d e g h p ht (refined eleven)).2

#print axioms actual_three_ten_third_nine
#print axioms IncomingElevenSevenResidualAt
#print axioms IncomingElevenThirdNineAt
#print axioms actual_incoming_eleven_third_nine
#print axioms refine_supplied_kfour_incoming_eleven_third_nine

end Direct196Nongrowth.KFourIncomingElevenThirdNine

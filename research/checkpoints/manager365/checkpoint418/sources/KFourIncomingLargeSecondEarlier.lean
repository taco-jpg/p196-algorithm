import P196.Direct196Nongrowth.KFourIncomingLargeSecond
import P196.Actual196TwoFourteenPZeroAOneFiveFiveThree

/-!
SAME actual t-6 predecessor of the retained t-5 paired prefix 5/5.
The flat prefix is 2/12. The growing alternative retains BOTH 14/0
and 14/9, with their genuine ordinary/reflected cuts.
The existing actual 14/0/(3 or 12) and 14/9/12 exclusions are consumed
only under the supplied t-5 third coefficient 3. They then force the
SAME selected predecessor to be nongrowing.
All original incoming-second alternatives and terminal correlations
remain in the first retained result.
SOURCE_ONLY_UNCOMPILED. No native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingLargeSecondEarlier

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourIncomingLargeSecond

set_option autoImplicit false
set_option Elab.async false

def LargeThirdResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  IncomingEntryProfiledRun t L 4 W d e g ∧
    ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
      columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
     ∃ (h : Nat → Nat) (U : Nat),
      LargeSecondHistoryAt t L W e g h U ∧
      LargeSecondTerminalAt (columnSum e L)
        (nextColumns (columnSum e L) L)
        (nextColumns (nextColumns (columnSum e L) L) L)
        (columnSum d L) L ∧
      LargeSecondThirdAt L W U d e g h)

structure LargeSecondEarlierAt
    (t U : Nat) (h p : Nat → Nat) (K : Nat) : Prop where
  canonical : Canonical (orbit 196 (t - 6)) p K
  numeric_edge : step (orbit 196 (t - 6)) = orbit 196 (t - 5)
  same_digits : SameIncomingDigits p h K U
  room : 4 ≤ K
  alternatives :
    (U = K ∧ carry (columnSum p K) K = 0 ∧
      columnSum p K 0 = 2 ∧ columnSum p K 1 = 12 ∧
      carry (columnSum p K) 1 = 0 ∧ carry (columnSum p K) 2 = 1 ∧
      carry (columnSum p K) (K - 1) = 1 ∧
      carry (columnSum p K) (K - 2) = 1) ∨
    (U = K + 1 ∧ carry (columnSum p K) K = 1 ∧
      columnSum p K 0 = 14 ∧ carry (columnSum p K) 1 = 1 ∧
      ((columnSum p K 1 = 0 ∧ carry (columnSum p K) 2 = 0 ∧
          carry (columnSum p K) (K - 1) = 0) ∨
       (columnSum p K 1 = 9 ∧ carry (columnSum p K) 2 = 1 ∧
          carry (columnSum p K) (K - 1) = 1 ∧
          carry (columnSum p K) (K - 2) = 1)))
  third_three_forces_flat :
    columnSum h U 2 = 3 → carry (columnSum p K) K = 0

private theorem five_five_previous_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3 ≤ K)
    (first : nextColumns q K 0 = 5)
    (second : nextColumns q K 1 = 5) :
    (carry q K = 0 ∧ q 0 = 2 ∧ q 1 = 12 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧
      carry q (K - 1) = 1 ∧ carry q (K - 2) = 1) ∨
    (carry q K = 1 ∧ q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0) ∨
       (q 1 = 9 ∧ carry q 2 = 1 ∧
        carry q (K - 1) = 1 ∧ carry q (K - 2) = 1))) := by
  have bound0 := ha.2.2.1 0 (by omega)
  have bound1 := ha.2.2.1 1 (by omega)
  have endBound := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have reverse1 := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have reverse2 := carry_bounded q K ha.2.2.1 (K - 2) (by omega)
  have zero : carry q 0 = 0 := rfl
  have index0 : K - 1 - 0 = K - 1 := by omega
  have index1 : K - 1 - 1 = K - 2 := by omega
  have cell0 := folded_carry_transition q K 0 (by omega) ha.2.2.2.1
  have cell1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have low1 : carry q 1 = q 0 / 10 := by
    simpa only [Nat.reduceAdd, zero, Nat.add_zero] using cell0.1
  have low2 : carry q 2 = (q 1 + carry q 1) / 10 := by
    simpa only [Nat.reduceAdd] using cell1.1
  have high0 : carry q K = (q 0 + carry q (K - 1)) / 10 := by
    simpa only [Nat.sub_zero, index0] using cell0.2
  have high1 : carry q (K - 1) =
      (q 1 + carry q (K - 2)) / 10 := by
    simpa only [index1] using cell1.2
  by_cases ending : carry q K = 0
  · have out0 := next_column_no_overflow q K 0 (by omega)
      ha.2.2.2.1 ending
    have out1 := next_column_no_overflow q K 1 (by omega)
      ha.2.2.2.1 ending
    simp only [Nat.reduceAdd, Nat.sub_zero, index0, zero, first] at out0
    simp only [Nat.reduceAdd, index1, second] at out1
    have fixed0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 1 := by
      omega
    exact Or.inl ⟨ending, fixed0.1, by omega, fixed0.2.1,
      by omega, fixed0.2.2, by omega⟩
  · have one : carry q K = 1 := by omega
    have out0 := RunAncestry.next_overflow_zero q K ha one
    rw [first] at out0
    have head : q 0 = 14 := by omega
    have ordinary : carry q 1 = 1 := by omega
    have out1 := RunAncestry.next_overflow_pos q K 1 ha one (by omega) (by omega)
    simp only [Nat.reduceSub, head, ordinary, second] at out1
    refine Or.inr ⟨one, head, ordinary, ?_⟩
    by_cases highZero : carry q (K - 1) = 0
    · exact Or.inl ⟨by omega, by omega, highZero⟩
    · have highOne : carry q (K - 1) = 1 := by omega
      exact Or.inr ⟨by omega, by omega, highOne, by omega⟩

private theorem actual_five_five_three_growth_impossible
    (t U K : Nat) (h p : Nat → Nat)
    (hp : Canonical (orbit 196 (t - 6)) p K)
    (room : 4 ≤ K) (digits : SameIncomingDigits p h K U)
    (first : columnSum h U 0 = 5)
    (second : columnSum h U 1 = 5)
    (third : columnSum h U 2 = 3)
    (ending : carry (columnSum p K) K = 1) : False := by
  have pa := NormalizationBridge.canonical_admissible _ _ _ hp
  have width : K + 1 = U := by
    simpa only [nextWidth, ending, Nat.one_ne_zero, if_false] using digits.width
  have image : SevenColumnProjection.wordPrefix
      (nextColumns (columnSum p K) K) 4 =
      [5, 5, 3, columnSum h U 3] := by
    change [nextColumns (columnSum p K) K 0,
      nextColumns (columnSum p K) K 1,
      nextColumns (columnSum p K) K 2,
      nextColumns (columnSum p K) K 3] =
      [5, 5, 3, columnSum h U 3]
    rw [digits.columns 0 (by omega), digits.columns 1 (by omega),
      digits.columns 2 (by omega), digits.columns 3 (by omega),
      first, second, third]
  obtain ⟨b, z, bBit, zBit, correlation, word⟩ :=
    Actual196TwoFourteenPZeroAOne.five_five_three_growing_prefix
      (columnSum h U 3) (columnSum p K) K pa room ending image
  by_cases bZero : b = 0
  · have bad : SevenColumnProjection.wordPrefix (columnSum p K) 3 =
        [14, 0, 3 + 9 * z] := by
      simpa only [bZero, Nat.mul_zero] using word
    exact Actual196TwoFourteenPZeroAOne.actual_fourteen_zero_three_plus_impossible
      (t - 6) K z p room zBit hp bad
  · have bOne : b = 1 := by omega
    have zOne := correlation bOne
    have bad : SevenColumnProjection.wordPrefix (columnSum p K) 3 =
        [14, 9, 12] := by
      simpa only [bOne, zOne, Nat.mul_one, Nat.reduceAdd] using word
    exact Actual196TwoFourteenPZeroAOne.actual_fourteen_nine_twelve_impossible
      (t - 6) K p room hp bad

theorem actual_large_second_earlier
    (t L W U : Nat) (d e g h : Nat → Nat)
    (ht : 110 ≤ t) (given : StrongFourFirstHit t L W d e g)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h) :
    StrongFourFirstHit t L W d e g ∧
      LargeSecondHistoryAt t L W e g h U ∧
      LargeSecondTerminalAt (columnSum e L)
        (nextColumns (columnSum e L) L)
        (nextColumns (nextColumns (columnSum e L) L) L)
        (columnSum d L) L ∧
      LargeSecondThirdAt L W U d e g h ∧
      ∃ (p : Nat → Nat) (K : Nat), LargeSecondEarlierAt t U h p K := by
  obtain ⟨p, K, hp, lower, _upper⟩ := numeric196_width_bounds (t - 6)
  have room : 4 ≤ K := by omega
  have time : t - 6 + 1 = t - 5 := by omega
  have numeric : step (orbit 196 (t - 6)) = orbit 196 (t - 5) := by
    change orbit 196 (t - 6 + 1) = orbit 196 (t - 5)
    rw [time]
  have digits := canonical_step_digits
    (orbit 196 (t - 6)) (orbit 196 (t - 5)) K U p h
    hp history.original.1 numeric
  have pa := NormalizationBridge.canonical_admissible _ _ _ hp
  have first : nextColumns (columnSum p K) K 0 = 5 := by
    rw [digits.columns 0 (by have := history.room.1; omega)]
    exact history.previous_outer
  have second : nextColumns (columnSum p K) K 1 = 5 := by
    rw [digits.columns 1 (by have := history.room.1; omega)]
    exact history.previous_second
  have modes := five_five_previous_ports (columnSum p K) K pa
    (by omega) first second
  have completeModes :
      (U = K ∧ carry (columnSum p K) K = 0 ∧
        columnSum p K 0 = 2 ∧ columnSum p K 1 = 12 ∧
        carry (columnSum p K) 1 = 0 ∧ carry (columnSum p K) 2 = 1 ∧
        carry (columnSum p K) (K - 1) = 1 ∧
        carry (columnSum p K) (K - 2) = 1) ∨
      (U = K + 1 ∧ carry (columnSum p K) K = 1 ∧
        columnSum p K 0 = 14 ∧ carry (columnSum p K) 1 = 1 ∧
        ((columnSum p K 1 = 0 ∧ carry (columnSum p K) 2 = 0 ∧
            carry (columnSum p K) (K - 1) = 0) ∨
         (columnSum p K 1 = 9 ∧ carry (columnSum p K) 2 = 1 ∧
            carry (columnSum p K) (K - 1) = 1 ∧
            carry (columnSum p K) (K - 2) = 1))) := by
    rcases modes with flat | grow
    · have width : U = K := by
        simpa only [nextWidth, flat.1, if_true] using digits.width.symm
      exact Or.inl ⟨width, flat⟩
    · have width : U = K + 1 := by
        simpa only [nextWidth, grow.1, Nat.one_ne_zero, if_false]
          using digits.width.symm
      exact Or.inr ⟨width, grow⟩
  have thirdThree : columnSum h U 2 = 3 →
      carry (columnSum p K) K = 0 := by
    intro value
    by_cases ending : carry (columnSum p K) K = 0
    · exact ending
    · have one : carry (columnSum p K) K = 1 := by
        have := digits.carry_bounds K (Nat.le_refl K)
        omega
      exact False.elim (actual_five_five_three_growth_impossible
        t U K h p hp room digits history.previous_outer
        history.previous_second value one)
  refine ⟨given, history, terminal, third, p, K, ?_⟩
  exact {
    canonical := hp
    numeric_edge := numeric
    same_digits := digits
    room := room
    alternatives := completeModes
    third_three_forces_flat := thirdThree
  }

theorem refine_supplied_kfour_large_earlier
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
    LargeThirdResidualAt t L W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h p : Nat → Nat) (U K : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h ∧
        LargeSecondEarlierAt t U h p K) := by
  have whole : LargeThirdResidualAt t L W d e g :=
    refine_supplied_kfour_large_third t L d ht hcan hfirst hpal
      W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, U, history, terminal, third⟩ := large
    obtain ⟨_given, _history, _terminal, _third, p, K, previous⟩ :=
      actual_large_second_earlier t L W U d e g h ht
        (hentry.strong.four rfl) history terminal third
    exact Or.inr ⟨h, p, U, K, history, terminal, third, previous⟩

#print axioms LargeThirdResidualAt
#print axioms LargeSecondEarlierAt
#print axioms actual_large_second_earlier
#print axioms refine_supplied_kfour_large_earlier

end Direct196Nongrowth.KFourIncomingLargeSecondEarlier

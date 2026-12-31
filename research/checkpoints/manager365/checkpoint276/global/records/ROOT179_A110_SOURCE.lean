import U18BinaryPullbackLanguage607
import P196.Direct196Nongrowth.Earlier100Prefix5311
import P196.Direct196Nongrowth.Earlier000AOneOneZeroTailGuard

/-! SOURCE_ONLY_UNCOMPILED.
Actual A110 first-port cut, using the already accepted U18 predecessor
enumeration instead of re-enumerating [10,7,11].
The original predecessor, width, ordinary carry and reflected carry are retained.
The physical tail has exactly two target coefficients, [1+9*c,18].
-/
namespace P196.Direct196Nongrowth.Earlier000AOneOneZeroActualSevenExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnProjection Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open P196.Direct196Nongrowth.U18BinaryPullback607
open P196.Direct196Nongrowth.Earlier000AOneOneZeroTailGuard
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem actual_ten_seven_eleven_one_or_ten_eighteen_impossible
    (t L c : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,7,11,1+9*c,18]) : False := by
  obtain ⟨d0,W0,hd0,_hLower,hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  have hLW : L = W0 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd0)
  rw [← hLW] at hUpper
  have ht : 4 ≤ t := by omega
  obtain ⟨e,K,he,hWidth,hMap⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hWidth
  have hMax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hImage : wordPrefix (nextColumns q K) 5 =
      wordPrefix (columnSum d L) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
       columnSum d L 3,columnSum d L 4]
    rw [hMap 0 (by omega),hMap 1 (by omega),hMap 2 (by omega),
      hMap 3 (by omega),hMap 4 (by omega)]
  have hFive := hImage.trans hp
  have hThree := congrArg (fun xs : List Nat => xs.take 3) hFive
  change wordPrefix (nextColumns q K) 3 = [10,7,11] at hThree
  have hRel := actual_longCompatible q K 3 ha (by decide) (by omega)
  rw [hThree] at hRel
  have hSource : q 0 = 9 ∧ (q 2 = 3 ∨ q 2 = 12) := by
    rcases prefix_seven_predecessors _ hRel with h | h | h
    · have hPrefix : q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 15 := by
        simpa [wordPrefix,segment] using h
      have hExcluded :=
        (P196.Direct196Nongrowth.Earlier100Prefix5311.actual196_after_three_no_prefix_five_three_eleven_or_fifteen
          (t-1) K e (by omega) he).2
      exact False.elim (hExcluded ⟨by omega,hPrefix.1,hPrefix.2.1,hPrefix.2.2⟩)
    · have hPrefix : q 0 = 9 ∧ q 1 = 17 ∧ q 2 = 3 := by
        simpa [wordPrefix,segment] using h
      exact ⟨hPrefix.1,Or.inl hPrefix.2.2⟩
    · have hPrefix : q 0 = 9 ∧ q 1 = 17 ∧ q 2 = 12 := by
        simpa [wordPrefix,segment] using h
      exact ⟨hPrefix.1,Or.inr hPrefix.2.2⟩
  have hNext0 := congrArg (fun xs : List Nat => xs.headD 0) hFive
  change nextColumns q K 0 = 10 at hNext0
  have hBound := carry_bounded q K ha.2.2.1 K (Nat.le_refl _)
  have hGrow : DecimalDigits.carry q K = 1 := by
    by_cases hFlat : DecimalDigits.carry q K = 0
    · have hCarry0 : DecimalDigits.carry q 0 = 0 := rfl
      have hCarry1 : DecimalDigits.carry q 1 = 0 := by
        simp only [DecimalDigits.carry,hSource.1]
      have h := next_column_no_overflow q K 0 ha.1 ha.2.2.2.1 hFlat
      simp only [Nat.sub_zero,Nat.zero_add,hNext0,hSource.1,
        hCarry0,hCarry1,hFlat] at h
      omega
    · omega
  have hLow : DecimalDigits.carry q 3 = q 2/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).1
    have hb := carry_bounded q K ha.2.2.1 2 (by omega)
    simp only [Nat.reduceAdd] at h
    rcases hSource.2 with hq | hq <;> rw [hq] at h ⊢ <;> omega
  have hHigh : DecimalDigits.carry q (K-2) = q 2/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    have hb := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le _ _)
    have hIndex : K-1-2 = K-3 := by omega
    rw [hIndex] at h
    rcases hSource.2 with hq | hq <;> rw [hq] at h ⊢ <;> omega
  have hTarget := congrArg (fun xs : List Nat => xs.drop 3) hFive
  change segment (nextColumns q K) 3 2 = [1+9*c,18] at hTarget
  have hPhysical := actual_overflowTail q K 3 2 ha (by decide) (by omega) hGrow
  have hShift : K-3+1 = K-2 := by omega
  have hTail : SevenColumn.OverflowTail [1+9*c,18] (segment q 3 2)
      (q 2) (q 2/10) (q 2/10) := by
    simpa only [Nat.reduceSub,hShift,hLow,hHigh,hTarget] using hPhysical
  have hPort : q 2/10 < 2 := by
    rcases hSource.2 with hq | hq <;> rw [hq] <;> decide
  have hPrev : 3+9*(q 2/10) = q 2 := by
    rcases hSource.2 with hq | hq <;> rw [hq] <;> decide
  apply growing_three_base_one_or_ten_then_eighteen_impossible
    c (q 2/10) (segment q 3 2) hc hPort
  rw [hPrev]
  exact hTail

#print axioms actual_ten_seven_eleven_one_or_ten_eighteen_impossible
end P196.Direct196Nongrowth.Earlier000AOneOneZeroActualSevenExcluded

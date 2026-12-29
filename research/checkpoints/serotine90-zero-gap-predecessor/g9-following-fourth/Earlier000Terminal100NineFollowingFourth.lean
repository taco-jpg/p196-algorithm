import P196.Direct196Nongrowth.Earlier000Terminal100InputTwelveExcluded
import P196.Direct196Nongrowth.Earlier000NineFollowingFourth

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original21 U3!=12 result and its SAME history.
The original D2 bound forces G3=9 -> G4>=4, and U3=13 then gives U4=7 or8.
There is no new terminal-coordinate or palindrome hypothesis. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100NineFollowingFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
open P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000Terminal100NineSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open P196.Direct196Nongrowth.Earlier000Terminal100NineExitStates
open P196.Direct196Nongrowth.Earlier000TwelveFourthReverseOne
open P196.Direct196Nongrowth.Earlier000Terminal100NineTwelveExcluded
open P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.Earlier000Terminal100InputTwelveExcluded
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_nine_following_fourth
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hD2 : columnSum d Z 2 ≤ 9) :
    (((((((((TerminalFourthNineContract T L W Z p g d ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       OutputNineFourthPorts (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1))))) ∧
       ExitLowProfile (u j) (v j) (r j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         OutputNineExitPorts (u j) (v j) (r j)
           (carry u (j + 1)) (carry v (j + 1)) (carry r (j + 1))
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8)) := by
  have hOld := actual196000_terminal100_input_twelve_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  refine ⟨hOld, ?_⟩
  intro hG9
  have hPrior := hOld.1
  have hExit := hPrior.1
  have hSpatial := hExit.1
  have hSix := hSpatial.1
  have hFourFive := hSix.1
  have hBase := hFourFive.1
  have hCore : TerminalFourthNineContract T L W Z p g d := hBase.1.1.1
  have hPrevious := hCore.1
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hWL : W = L := hSpatial.2.1
  have hUGMap : ∀ i, i < W → nextColumns r L i = columnSum g W i :=
    hSpatial.2.2.1
  have hL5 : 5 ≤ L := hPrevious.1.2.1
  have hW5 : 5 ≤ W := by
    rw [hWL]
    exact hL5
  have hG2 : columnSum g W 2 = 9 := hPrevious.2.2
  have hT3 : 3 ≤ T := Nat.le_trans (by decide : 3 ≤ 8) hT
  have hFlags := actual196_later_nongrowth_flags T W g hT3 hg hcG hlater
  let q := columnSum g W
  let e := nextColumns q W
  let b := nextColumns e (W + 1)
  let rawD := nextColumns b (W + 1)
  have hQGrow : carry q W = 1 := hcG
  have hERaw : carry (nextColumns q W) (W + 1) = 0 := hFlags.1
  have hBRaw : carry (nextColumns (nextColumns q W) (W + 1)) (W + 1) = 0 :=
    hFlags.2.1
  have hIter : iterPairs q W 3 = (W + 1, rawD) := by
    simp only [iterPairs, nextWidth, hQGrow, Nat.one_ne_zero,
      if_false, hERaw, hBRaw, if_true]
    rfl
  have hZW : Z = W + 1 := hPrevious.2.1.2.1
  have h2Z : 2 < Z := by
    rw [hZW]
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (by decide : 2 < 5) hW5) (Nat.le_succ W)
  have hMap2 : rawD 2 = columnSum d Z 2 := by
    have hm := hPrevious.2.1.2.2.1 2 h2Z
    change (iterPairs q W 3).2 2 = columnSum d Z 2 at hm
    simpa only [hIter] using hm
  have hD2Raw : rawD 2 ≤ 9 := by
    simpa only [hMap2] using hD2
  have hFour : 4 ≤ columnSum g W 4 :=
    (physical_terminal_nine_next_ge_four q W
      (canonical_admissible _ _ _ hg) hW5 hG hG1 hG2 hG9
      hQGrow hERaw hBRaw hD2Raw).2
  refine ⟨hFour, ?_⟩
  intro hU13
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have h3W : 3 < W := Nat.lt_of_lt_of_le (by decide : 3 < 5) hW5
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hW5
  have hRawG3 : nextColumns r L 3 = 9 := (hUGMap 3 h3W).trans hG9
  have hRawG4 : 4 ≤ nextColumns r L 4 := (hUGMap 4 h4W).symm ▸ hFour
  have hFourth : FourthNineResult u L (columnSum g W 3) := hCore.2
  obtain ⟨_hV2, _hR2, hBackU3, hBackV3, hBackR3,
    hLowU3, hLowV3, hLowR3, _hProfile, _hInputs, _hUpper, _hNeutral⟩ := hFourth
  have hState : NeutralFlatState u L 3 :=
    ⟨hLowU3, hLowV3, hLowR3, hBackU3, hBackV3, hBackR3⟩
  exact physical_thirteen_nine_next_range u L hu hL5 hcU hcV hcR
    hState hU13 hRawG3 hRawG4

#print axioms actual196000_terminal100_nine_following_fourth
end P196.Direct196Nongrowth.Earlier000Terminal100NineFollowingFourth

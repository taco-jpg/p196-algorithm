import P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
import P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
import P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Retain the complete original21 parent and its SAME U/V/R/G whole map.
Attach output-nine ports and the first nonnine U column on these exact rows.
G may still be9 at that U exit; the corresponding four-port condition is retained.
No D3/D4, clock, head, or actual predecessor premise is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100NineSpatial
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_nine_spatial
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
    (((((TerminalFourthNineContract T L W Z p g d ∧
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
           (carry r (L - (j + 1))))) := by
  have hOld := actual196000_terminal100_low_six_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hBase := hOld.1.1
  have hCore : TerminalFourthNineContract T L W Z p g d := hBase.1.1.1
  have hPrevious := hCore.1
  have hParents := hPrevious.1.1
  have hWL : W = L := hParents.1.1
  have hL5 : 5 ≤ L := hPrevious.1.2.1
  have h3L : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 5) hL5
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry (nextColumns u L) L = 0 := hcV
  have hRFlat : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hMap : ∀ i, i < W → nextColumns r L i = columnSum g W i := by
    intro i hiW
    have h := hParents.1.2.1 i hiW
    change (iterPairs u L 3).2 i = columnSum g W i at h
    simpa only [iterPairs, nextWidth, hUFlat, hVFlat, hRFlat, if_true] using h
  have hFourth : FourthNineResult u L (columnSum g W 3) := hCore.2
  obtain ⟨_hV2, _hR2, hBackU3, hBackV3, hBackR3,
    hLowU3, hLowV3, hLowR3, hP3, _hInput, _hUpper, _hNeutral⟩ := hFourth
  have hState3 : NeutralFlatState u L 3 :=
    ⟨hLowU3, hLowV3, hLowR3, hBackU3, hBackV3, hBackR3⟩
  have hHead : u 0 ≠ 9 := by
    change columnSum p L 0 ≠ 9
    rw [hu0]
    decide
  have hFirst := neutral_flat_first_non_nine u L 3 hu h3L hHead
    hUFlat hVFlat hRFlat hState3
  refine ⟨hOld, hWL, hMap, ?_, ?_⟩
  · intro hG9
    exact (output_nine_fourth_ports (u 3) (v 3) (r 3) (columnSum g W 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hP3 hG9).2
  · obtain ⟨j, hjStart, hjL, hNon, hPrefix, hStateJ, hProfile, hCases⟩ := hFirst.2
    have hjW : j < W := by
      rw [hWL]
      exact hjL
    have hActualProfile : FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
        (carry u (L - (j + 1))) (carry v (L - (j + 1)))
        (carry r (L - (j + 1))) := by
      simpa only [hMap j hjW] using hProfile
    refine ⟨j, hjStart, hjL, hNon, ?_, hStateJ, hActualProfile, hCases, ?_⟩
    · intro i hiStart hiEnd
      obtain ⟨hUi, hVi, hRi, hGi⟩ := hPrefix i hiStart hiEnd
      have hiW : i < W := by
        rw [hWL]
        exact Nat.lt_trans hiEnd hjL
      exact ⟨hUi, hVi, hRi, (hMap i hiW).symm.trans hGi⟩
    · intro hG9
      exact (output_nine_fourth_ports (u j) (v j) (r j) (columnSum g W j)
        (carry u (L - (j + 1))) (carry v (L - (j + 1)))
        (carry r (L - (j + 1))) hActualProfile hG9).2

#print axioms actual196000_terminal100_nine_spatial
end P196.Direct196Nongrowth.Earlier000Terminal100NineSpatial

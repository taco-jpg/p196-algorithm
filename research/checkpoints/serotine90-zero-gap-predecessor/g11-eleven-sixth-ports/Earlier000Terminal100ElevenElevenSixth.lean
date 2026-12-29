import P196.Direct196Nongrowth.Earlier000Terminal100ElevenThreeExcluded
import P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original23 G4=3 parent and the entire SAME strongest
six-witness ancestor result. On G3=11,G4=11, correlate both G5=7/16
alternatives with U/V/R, terminal E/B and the original S/Q sixth ports.
No new premise, witness substitution, or complete G11 exclusion is claimed. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenTerminalFifth
open P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenTwoExcluded
open P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenThreeExcluded
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_eleven_eleven_sixth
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
    (hD2 : columnSum d Z 2 ≤ 9)
    (hD3 : columnSum d Z 3 ≤ 9)
    (hpal : Palindrome (orbit 196 (T + 1))) :
    ((    (    (((    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
    ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
      TenElevenFifthResult (columnSum p L) L
        (columnSum g W 3) (columnSum g W 4))) ∧
    (∃ a K e J b H,
      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5)))) ∧
    (∃ a K e J b H,
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        TenElevenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (columnSum g W 3 = 11 →
      ElevenTerminalPorts (columnSum g W) (columnSum d Z) W)) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 11 →
      ElevenGlobalFifthResult (columnSum g W) (columnSum d Z) W)) ∧
    (columnSum g W 3 = 11 →
      (columnSum p L 4 = 12 → 8 ≤ columnSum p L 5) ∧
      columnSum g W 4 ≠ 2)) ∧
    (columnSum g W 3 = 11 → columnSum g W 4 ≠ 3)) ∧
    (∃ a K e J b H,
      (
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        TenElevenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
       ElevenElevenTerminalSixth (columnSum g W) W ∧
       (let u := columnSum p L
         let v := nextColumns u L
         let r := nextColumns v L
         TenElevenFifthResult u L 11 11 ∧
         u 4 = 13 ∧ v 4 = 7 ∧ r 4 = 15 ∧
         carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
         ElevenElevenSixthCases u L (columnSum g W 5)) ∧
       ElevenElevenAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K L)) := by
  have hOld := actual196000_terminal100_eleven_three_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  have hTwo := hOld.1
  have hGlobal := hTwo.1
  have hStrongest := hGlobal.1.1
  obtain ⟨a, K, e, J, b, H, hAll⟩ := hStrongest.2
  refine ⟨hOld, a, K, e, J, b, H, hAll, ?_⟩
  intro hEleven hG4
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inr hEleven
  have hWitness := hAll.1
  have hIncoming := hAll.2 hCase
  have hTen := (hWitness.2 hCase).1
  have hAncestorFifth := (hWitness.2 hCase).2.1
  have hK9 : 9 ≤ K := hIncoming.2.1.2.2.1
  have hL10 : 10 ≤ L := hIncoming.2.1.2.2.2
  have hK6 : 6 ≤ K := Nat.le_trans (by decide : 6 ≤ 9) hK9
  have hL6 : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 10) hL10
  obtain ⟨hQCan, hSCan, _hBCan, hHistory, _hFourth, _hAge,
    _hH6, _hJH, _hBIncoming, _hMapBS, _hIterWidth, _hIterMap, _hHigh⟩ := hWitness.1.1
  have hTenEleven : TenElevenFifthResult (columnSum p L) L 11 11 := by
    simpa only [hEleven, hG4] using hTen
  have hPrevious := hGlobal.1.2.1.1.1
  have hParents := hPrevious.1.1
  have hWL : W = L := hParents.1.1
  have hW6 : 6 ≤ W := by simpa only [hWL] using hL6
  have h5W : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 6) hW6
  let u := columnSum p L
  let rawG := nextColumns (nextColumns (nextColumns u L) L) L
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry (nextColumns u L) L = 0 := hcV
  have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hMapG5 : rawG 5 = columnSum g W 5 := by
    have hm := hParents.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at hm
    simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using hm
  have hT3 : 3 ≤ T := Nat.le_trans (by decide : 3 ≤ 8) hT
  have hFlags := actual196_later_nongrowth_flags T W g hT3 hg hcG hlater
  have hTerminal := terminal_eleven_eleven_sixth_ports
    (columnSum g W) (columnSum d Z) W (canonical_admissible _ _ _ hg)
    hW6 hcG hFlags.1 (hGlobal.2.2.2.2 hEleven) hG4
  have hRawChoice : rawG 5 = 7 ∨ rawG 5 = 16 := by
    rcases hTerminal.2.1 with hSeven | hSixteen
    · exact Or.inl (hMapG5.trans hSeven.1)
    · exact Or.inr (hMapG5.trans hSixteen.1)
  obtain ⟨hF, hU4, hV4, hR4, hBackU5, hBackV5, hBackR5, hSixth⟩ :=
    physical_eleven_eleven_sixth (columnSum p L) L (canonical_admissible _ _ _ hp)
      hL6 hcU hcV hcR hTenEleven hRawChoice
  have hU5 : columnSum p L 5 = 5 ∨ columnSum p L 5 = 6 := by
    rcases hSixth with hSeven | hSixteen
    · exact Or.inl hSeven.2.1
    · exact Or.inr hSixteen.2.1
  have hSixthG : ElevenElevenSixthCases (columnSum p L) L (columnSum g W 5) := by
    rw [← hMapG5]
    exact hSixth
  have hAncestor := physical_eleven_eleven_ancestor_sixth
    (columnSum e J) (columnSum a K) (columnSum p L) J K L
    (canonical_admissible _ _ _ hSCan) (canonical_admissible _ _ _ hQCan)
    hK6 hHistory hAncestorFifth hU4 hU5
  exact ⟨hTerminal.2,
    ⟨hF, hU4, hV4, hR4, hBackU5, hBackV5, hBackR5, hSixthG⟩, hAncestor⟩

#print axioms actual196000_terminal100_eleven_eleven_sixth
end P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSixth

import P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
import P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
import P196.Direct196Nongrowth.Earlier000Terminal100FourthLow

/-! SOURCE_ONLY_UNCOMPILED.
The original full22 hypotheses are unchanged. Both the entire preceding low4/5/6
result and the entire terminal-fourth result are retained literally.
The final SAME ancestor tuple is retained completely. Output7 narrows the next
column to two correlated cases using D3<=9; no D4 or parity premise is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100LowSevenFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
open P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
open P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTailOuterHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenActualTerminalPorts (g d : Nat → Nat) (W Z : Nat) : Prop :=
  let rawG := columnSum g W
  let e := nextColumns rawG W
  let b := nextColumns e (W + 1)
  carry e (W - 3) = 0 ∧ columnSum d Z 2 = 9 ∧
  columnSum d Z 3 = 8 + carry b (W - 3)

def SevenMatchedFifth (s q u g : Nat → Nat) (J K L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧
  q 4 = 0 ∧ carry q (K - 4) = 0 ∧ carry q 4 = 0 ∧
  s 4 = 9 ∧ carry s (J - 5) = 1 ∧ carry s 4 = 1 ∧ carry s 5 = 1 ∧
  SevenFifthEquations (u 4) (v 4) (r 4) (g 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
  SevenFifthProfiles (u 4) (v 4) (r 4) (g 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))

private theorem thirteen_same_ancestor
    (s q u : Nat → Nat) (J K : Nat)
    (h : AncestorFourthFourBranches s q u J K) (hU : u 3 = 13) :
    s 3 = 11 ∧ q 3 = 3 := by
  rcases h with h9 | h12 | h13 | h14
  · have hOther := h9.2.2.1
    omega
  · have hOther := h12.2.2.1
    omega
  · exact ⟨h13.1, h13.2.1⟩
  · have hOther := h14.2.2.1
    omega

theorem actual196000_terminal100_low_seven_fifth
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
    (hD3 : columnSum d Z 3 ≤ 9) :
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
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 7 →
        SevenActualTerminalPorts g d W Z ∧
        SevenMatchedFifth (columnSum e J) (columnSum a K)
          (columnSum p L) (columnSum g W) J K L)) := by
  have hOld := actual196000_terminal100_low_six_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  have hTerminal := actual196000_terminal100_fourth_low
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hBase := hOld.1.1
  obtain ⟨a, K, e, J, b, H, hSame⟩ := hBase.2
  refine ⟨hOld, hTerminal, a, K, e, J, b, H, hSame, ?_⟩
  intro hG7
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let q := columnSum a K
  let s := columnSum e J
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  have hFourth : FourthNineResult u L (rawG 3) := hBase.1.1.1.2
  have hPorts : FourthNineProfiles (u 3) (v 3) (r 3) (rawG 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  have hU13 : u 3 = 13 :=
    (low_seven_fourth_profiles (u 3) (v 3) (r 3) (rawG 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hG7).2.1
  have hWitness := hSame.1
  have hBranches : AncestorFourthFourBranches s q u J K := hSame.2.2.1
  obtain ⟨ha, he, _hb, hHistory, hProfile,
    _hAge, _hH6, _hWidth, _hIncoming, _hMapB, _hWidth3, _hWhole3, _hTail⟩ := hWitness
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIterWidth, _hIterMap, hQ, hS⟩ := hHistory
  have hJ7 : 7 ≤ J := hProfile.1
  have hK5 : 5 ≤ K := by omega
  have hL5 : 5 ≤ L := by omega
  have hThirteen := thirteen_same_ancestor s q u J K hBranches hU13
  have hS3 : s 3 = 11 := hThirteen.1
  have hQ3 : q 3 = 3 := hThirteen.2
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hq : Admissible K q := canonical_admissible _ _ _ ha
  have hs : Admissible J s := canonical_admissible _ _ _ he
  have hUGrowLower := growing_fourth_lower_of_third_three q K hq hK5 hQ.1 hQ3
  have hMapQ4 : nextColumns q K 4 = u 4 := hMapQ 4 (by omega)
  have hU4Lower : 3 ≤ u 4 := by
    simpa only [hMapQ4] using hUGrowLower
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hBalance := physical_seven_fifth_balance u L (rawG 3)
    hu hL5 hUFlat hVFlat hRFlat hFourth hG7 hU4Lower
  have hEqRaw : SevenFifthEquations (u 4) (v 4) (r 4) (nextColumns r L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) := hBalance.2.1
  have hPrior := hTerminal.1.1
  have hParents := hPrior.1.1
  have hWL : W = L := hParents.1.1
  have hW5 : 5 ≤ W := by simpa only [hWL] using hL5
  have h4W : 4 < W := by omega
  have hMapG4 : nextColumns r L 4 = rawG 4 := by
    have hm := hParents.1.2.1 4 h4W
    change (iterPairs u L 3).2 4 = rawG 4 at hm
    have hVFlatExpanded : carry (nextColumns u L) L = 0 := hVFlat
    have hRFlatExpanded : carry (nextColumns (nextColumns u L) L) L = 0 := hRFlat
    simpa only [iterPairs, nextWidth, hUFlat, hVFlatExpanded, hRFlatExpanded, if_true] using hm
  have hEq : SevenFifthEquations (u 4) (v 4) (r 4) (rawG 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) := by
    simpa only [hMapG4] using hEqRaw
  have hG4Lower : 9 ≤ rawG 4 := by
    have hBalanceNamed : 9 ≤ nextColumns r L 4 := hBalance.2.2
    simpa only [hMapG4] using hBalanceNamed
  have hFlags := actual196_later_nongrowth_flags T W g (by omega) hg hcG hlater
  have hRawG : Admissible W rawG := canonical_admissible _ _ _ hg
  have hGrow : carry rawG W = 1 := hcG
  have hEFlat : carry rawE (W + 1) = 0 := hFlags.1
  have hRawE : Admissible (W + 1) rawE := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using
      admissible_next rawG W hRawG
  have hRawB : Admissible (W + 1) rawB := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next rawE (W + 1) hRawE
  have hX := carry_bounded rawG W hRawG.2.2.1 (W - 4) (Nat.sub_le W 4)
  have hY := carry_bounded rawE (W + 1) hRawE.2.2.1 (W - 3)
    (Nat.le_trans (Nat.sub_le W 3) (Nat.le_succ W))
  have hZ := carry_bounded rawB (W + 1) hRawB.2.2.1 (W - 3)
    (Nat.le_trans (Nat.sub_le W 3) (Nat.le_succ W))
  have hActualMap : ActualTerminalFourthMap g d W Z := hTerminal.2.1
  have hPair : terminalFourthValues 7 (carry rawG (W - 4))
      (carry rawE (W - 3)) (carry rawB (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3) := by
    have hPair0 : terminalFourthValues (rawG 3) (carry rawG (W - 4))
        (carry rawE (W - 3)) (carry rawB (W - 3)) =
        (columnSum d Z 2, columnSum d Z 3) := hActualMap.2
    have hG7Named : rawG 3 = 7 := hG7
    simpa only [hG7Named] using hPair0
  have hZero := terminal_seven_fourth_zero_port
    (carry rawG (W - 4)) (carry rawE (W - 3)) (carry rawB (W - 3))
    (columnSum d Z 2) (columnSum d Z 3) hX hY hZ hPair hD3
  have hSmall : rawG 4 = 10 ∨ rawG 4 = 11 :=
    physical_growing_seven_small_fifth rawG W hRawG hW5 hGrow hG7 hZero.1 hG4Lower
  have hNext := seven_fifth_correlated (u 4) (v 4) (r 4) (rawG 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) hEq hSmall
  have hU4 : u 4 = 3 := hNext.2.1
  have hQLow3 : carry q 3 = 1 := hQ.2.2.2.2.2.2.2.1
  have hSLow3 : carry s 3 = 0 := hS.2.2.2.2.2.2.2.1
  obtain ⟨hQ4, hQBack4, hQLow4, hS4, hSBack5, hSLow4, hSLow5⟩ :=
    physical_seven_upstream_fifth s q u J K L hs hq hKJ hLK hJ7
      hS.1 hQ.1 hMapS hMapQ hS3 hQ3 hSLow3 hQLow3 hU4
  refine ⟨?_, ?_⟩
  · exact hZero
  · exact ⟨hS3, hQ3, hU13, hQ4, hQBack4, hQLow4,
      hS4, hSBack5, hSLow4, hSLow5, hEq, hNext.2⟩

#print axioms actual196000_terminal100_low_seven_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100LowSevenFifth

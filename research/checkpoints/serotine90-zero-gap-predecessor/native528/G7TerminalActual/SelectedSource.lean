import P196.Direct196Nongrowth.Earlier000Terminal100LowSevenFifth
import P196.Direct196Nongrowth.TerminalSevenFifthConsequence

/-! SOURCE_ONLY_UNCOMPILED.
The entire original22 G7 refinement is retained. No D4 bound is added.
The SAME terminal map exposes the consequence at D4:
the G4=10 branch is high, while G4=11 keeps both correlated terminal pairs. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SevenTerminalFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100LowSevenFifth
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.TerminalSevenFifthConsequence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def ActualSevenFifthResult (g d : Nat → Nat) (W Z : Nat) : Prop :=
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  rawE 3 = 17 ∧ carry rawE 4 = 1 ∧ carry rawB 4 = 1 ∧ carry rawE (W - 3) = 0 ∧
  SevenFifthTerminalScalars (rawG 4) (rawE 4) (rawB 4)
    (columnSum d Z 3) (columnSum d Z 4)
    (carry rawE (W - 4)) (carry rawB (W - 4)) (carry rawB (W - 3))

private theorem matched_output_small
    (s q u g : Nat → Nat) (J K L : Nat)
    (h : SevenMatchedFifth s q u g J K L) : g 4 = 10 ∨ g 4 = 11 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hProfiles⟩ := h
  obtain ⟨_, _, _, hCases⟩ := hProfiles
  rcases hCases with h10 | h11
  · exact Or.inl h10.2.1
  · exact Or.inr h11.2.1

theorem actual196000_terminal100_seven_terminal_fifth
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

    ((((((TerminalFourthNineContract T L W Z p g d ∧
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
          (columnSum p L) (columnSum g W) J K L))) ∧
    (columnSum g W 3 = 7 → ActualSevenFifthResult g d W Z) := by
  have hOld := actual196000_terminal100_low_seven_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  refine ⟨hOld, ?_⟩
  intro hG7
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  let rawD := nextColumns rawB (W + 1)
  have hTerminal := hOld.2.1
  have hPrior := hTerminal.1.1
  have hParents := hPrior.1.1
  have hWL : W = L := hParents.1.1
  have hL5 : 5 ≤ L := hPrior.1.2.1
  have hW5 : 5 ≤ W := by simpa only [hWL] using hL5
  have hG2 : rawG 2 = 9 := hPrior.2.2
  have hG3 : rawG 3 = 7 := hG7
  obtain ⟨a, K, e, J, b, H, _hSame, hCase⟩ := hOld.2.2
  have hSmall : rawG 4 = 10 ∨ rawG 4 = 11 :=
    matched_output_small (columnSum e J) (columnSum a K) (columnSum p L)
      rawG J K L (hCase hG7).2
  have hFlags := actual196_later_nongrowth_flags T W g (by omega) hg hcG hlater
  have hRawG : Admissible W rawG := canonical_admissible _ _ _ hg
  have hGrow : carry rawG W = 1 := hcG
  have hEFlat : carry rawE (W + 1) = 0 := hFlags.1
  have hBFlat : carry rawB (W + 1) = 0 := hFlags.2.1
  have hIter : iterPairs rawG W 3 = (W + 1, rawD) := by
    have hEFlatExpanded : carry (nextColumns rawG W) (W + 1) = 0 := hEFlat
    have hBFlatExpanded : carry (nextColumns (nextColumns rawG W) (W + 1)) (W + 1) = 0 := hBFlat
    change iterPairs rawG W 3 =
      (W + 1, nextColumns (nextColumns (nextColumns rawG W) (W + 1)) (W + 1))
    simp only [iterPairs, nextWidth, hGrow, Nat.one_ne_zero, if_false,
      hEFlatExpanded, hBFlatExpanded, if_true]
  have hFinal := hPrior.2.1
  have hWidth : Z = W + 1 := hFinal.2.1
  have h3Z : 3 < Z := by omega
  have h4Z : 4 < Z := by omega
  have hMap : ∀ i, i < Z → rawD i = columnSum d Z i := by
    intro i hi
    have hm := hFinal.2.2.1 i hi
    change (iterPairs rawG W 3).2 i = columnSum d Z i at hm
    simpa only [hIter] using hm
  have hMap3 := hMap 3 h3Z
  have hMap4 := hMap 4 h4Z
  have hD3Raw : rawD 3 ≤ 9 := by simpa only [hMap3] using hD3
  have hPhysical := physical_terminal_seven_fifth_consequence rawG W hRawG hW5
    hG hG1 hG2 hG3 hGrow hEFlat hBFlat hD3Raw hSmall
  have hResult : TerminalSevenFifthResult rawG W := hPhysical.2
  change rawE 3 = 17 ∧ carry rawE 4 = 1 ∧ carry rawB 4 = 1 ∧
    carry rawE (W - 3) = 0 ∧
    SevenFifthTerminalScalars (rawG 4) (rawE 4) (rawB 4) (rawD 3) (rawD 4)
      (carry rawE (W - 4)) (carry rawB (W - 4)) (carry rawB (W - 3)) at hResult
  rw [hMap3, hMap4] at hResult
  exact hResult

#print axioms actual196000_terminal100_seven_terminal_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100SevenTerminalFifth

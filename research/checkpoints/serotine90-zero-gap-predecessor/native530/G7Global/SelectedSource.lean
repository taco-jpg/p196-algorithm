import P196.Direct196Nongrowth.Earlier000Terminal100SevenTerminalFifth
import P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface

#eval (show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "G7_PHASE imports_ready"
  out.flush)

/-! SOURCE_ONLY_UNCOMPILED.
This global consumer retains the entire original22 result and adds the original
next-palindrome hypothesis. It reuses the existing SAME canonical D all-low
interface. No D4 premise is inserted into the local22 theorem.
The G3=7 branch therefore has G4=11; both remaining terminal pairs are retained. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalFifth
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
open P196.Direct196Nongrowth.Earlier000Terminal100SevenTerminalFifth
open P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenGlobalFifthResult (p g d : Nat → Nat) (L W Z : Nat) : Prop :=
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  rawG 4 = 11 ∧ u 4 = 3 ∧ v 4 = 7 ∧ r 4 = 15 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
  rawE 4 = 9 ∧ carry rawE (W - 4) = 0 ∧ rawB 4 = 9 ∧
  carry rawB (W - 3) = carry rawB (W - 4) ∧
  ((carry rawB (W - 4) = 0 ∧ columnSum d Z 3 = 8 ∧ columnSum d Z 4 = 9) ∨
   (carry rawB (W - 4) = 1 ∧ columnSum d Z 3 = 9 ∧ columnSum d Z 4 = 0))

#eval (show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "G7_PHASE result_definition_ready"
  out.flush)

theorem actual196000_terminal100_seven_global_fifth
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
    (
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
    (columnSum g W 3 = 7 → ActualSevenFifthResult g d W Z)) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 7 → SevenGlobalFifthResult p g d L W Z) := by
  have hOld := actual196000_terminal100_seven_terminal_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hFlat : carry (columnSum d Z) Z = 0 :=
    hlater T (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hT)
      (by decide : 0 < 3)) (Nat.le_refl T) d Z hd
  have hTerminal := hOld.1.2.1
  have hPrior := hTerminal.1.1
  have hLow := terminal_fourth_low_of_global_hit
    T L W Z p g d hd hPrior hFlat hpal
  refine ⟨hOld, hFlat, hLow.1, hLow.2, ?_⟩
  intro hG7
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  have hResult := hOld.2 hG7
  change rawE 3 = 17 ∧ carry rawE 4 = 1 ∧ carry rawB 4 = 1 ∧
    carry rawE (W - 3) = 0 ∧
    SevenFifthTerminalScalars (rawG 4) (rawE 4) (rawB 4)
      (columnSum d Z 3) (columnSum d Z 4)
      (carry rawE (W - 4)) (carry rawB (W - 4))
      (carry rawB (W - 3)) at hResult
  have hScalars := hResult.2.2.2.2
  have hG11 : rawG 4 = 11 := hScalars.2.2 hLow.2
  have hTerminal11 := hScalars.2.1 hG11
  obtain ⟨a, K, e, J, b, H, _hSame, hCase⟩ := hOld.1.2.2
  have hMatched := (hCase hG7).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hProfiles⟩ := hMatched
  have hProfile : SevenFifthProfiles (u 4) (v 4) (r 4) (rawG 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) := hProfiles
  obtain ⟨hU, hV, hBackU, hCases⟩ := hProfile
  have hFifteen : r 4 = 15 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 := by
    rcases hCases with hTen | hEleven
    · have hFalse : (10 : Nat) = 11 := hTen.2.1.symm.trans hG11
      cases hFalse
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2⟩
  exact ⟨hG11, hU, hV, hFifteen.1, hBackU,
    hFifteen.2.1, hFifteen.2.2, hTerminal11⟩

#eval (show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "G7_PHASE theorem_ready"
  out.flush)

#print axioms actual196000_terminal100_seven_global_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalFifth

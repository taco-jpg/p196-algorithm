import P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
import P196.Direct196Nongrowth.Earlier000FiveSevenFourGrowingFourthBound

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The entire prior21-input conclusion is retained literally.
The SAME a,K,e,J,b,H witnesses retain every canonical row, inverse,
active map, iterPairs map, carry port 和 conditional sixth-column bound.
The existing growing574 fourth bound removes only the S3=14 branch.
The S3=12,Q3=4,U3=14 branch remains, with its boundary12 incoming ports.
No age, occurrence, third-column or fourth-column premise is added.
-/
namespace P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000FiveSevenFourGrowingFourthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- The original four surviving branches, with the same reflected ports. -/
def AncestorFourthFourBranches (s q u : Nat → Nat) (J K : Nat) : Prop :=
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)

private theorem active_four (J : Nat) (hJ : 7 ≤ J) :
    0 < J ∧ 1 < J ∧ 2 < J ∧ 3 < J := by omega

private theorem exclude_fourteen (s q u : Nat → Nat) (J K : Nat)
    (hOld : AncestorFourthResult s q u J K) (hBound : s 3 ≤ 12) :
    AncestorFourthFourBranches s q u J K := by
  unfold AncestorFourthFourBranches
  rcases hOld.2.2.1 with h9 | h11a | h11b | h12 | h14
  · exact Or.inl h9
  · exact Or.inr (Or.inl h11a)
  · exact Or.inr (Or.inr (Or.inl h11b))
  · exact Or.inr (Or.inr (Or.inr h12))
  · have hFourteen := h14.1
    omega

theorem actual196000_terminal100_ancestor_four_branches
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
    ((TerminalFourthNineContract T L W Z p g d ∧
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
        carry (columnSum b H) (H - 4) = 1)) := by
  have hOld := actual196000_terminal100_ancestor_incoming_growth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  obtain ⟨a, K, e, J, b, H, ha, he, hb, hHistory, hProfile,
    hAge, hH6, hWidth, hPorts, hMap, hWidth3, hWhole3, hTail⟩ := hOld.2
  have hHistorySaved := hHistory
  rcases hHistory with ⟨_, _, _, _, _, _, _, _, _, hS⟩
  obtain ⟨hJ0, hJ1, hJ2, hJ3⟩ := active_four J hProfile.1
  have hRaw := growing_five_seven_four_fourth_bound
    (columnSum b H) H
    (NormalizationBridge.canonical_admissible (orbit 196 (T - 9)) b H hb)
    (Nat.le_trans (by decide : 3 ≤ 6) hH6) hPorts.1
    ((hMap 0 hJ0).trans hS.2.2.1)
    ((hMap 1 hJ1).trans hS.2.2.2.1)
    ((hMap 2 hJ2).trans hS.2.2.2.2.1)
  have hMap3 := hMap 3 hJ3
  rw [hMap3] at hRaw
  have hReduced := exclude_fourteen
    (columnSum e J) (columnSum a K) (columnSum p L) J K hProfile hRaw.1
  exact ⟨hOld, a, K, e, J, b, H,
    ⟨ha, he, hb, hHistorySaved, hProfile, hAge, hH6, hWidth,
      hPorts, hMap, hWidth3, hWhole3, hTail⟩,
    hRaw.1, hReduced, hRaw.2⟩

#print axioms actual196000_terminal100_ancestor_four_branches
end P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches

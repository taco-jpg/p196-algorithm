import P196.Direct196Nongrowth.Earlier000Terminal100TenElevenAncestorFifth
import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The original21 inputs, ENTIRE prior S/Q result and SAME full six-witness
contract remain literal. The new implication refines the SAME B -> S edge,
derives active widths from symmetry and transports the next-column bounds.
No new age, width, D3/D4, mode or palindromicity premise is introduced. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem ancestor_fifth_range (a q s x y z low : Nat)
    (h : TenElevenAncestorCases a q s x y z low) : 12 ≤ s ∧ s ≤ 18 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h
  · rcases h with h | h
    · have hs := h.2.1
      omega
    · have hs := h.2.1
      omega
  · rcases h with h | h
    · have hs := h.2.1
      omega
    · have hs := h.2.1
      omega
  · rcases h with h | h
    · have hs := h.2.1
      omega
    · have hs := h.2.1
      omega
  · rcases h with h | h
    · have hs := h.2.1
      omega
    · have hs := h.2.1
      omega
  · have hs := h.2.2.1
    omega

private theorem width_nine (s : Nat → Nat) (J : Nat) (hJ : 7 ≤ J)
    (hSym : ∀ i, i < J → s i = s (J - 1 - i))
    (hS2 : s 2 = 4) (hS3 : s 3 = 11) (hS4 : 12 ≤ s 4) : 9 ≤ J := by
  by_cases h : 9 ≤ J
  · exact h
  · have hCases : J = 7 ∨ J = 8 := by omega
    rcases hCases with hSeven | hEight
    · subst J
      have hReflection := hSym 4 (by decide : 4 < 7)
      change s 4 = s 2 at hReflection
      have hValue : s 4 = 4 := hReflection.trans hS2
      omega
    · subst J
      have hReflection := hSym 4 (by decide : 4 < 8)
      change s 4 = s 3 at hReflection
      have hValue : s 4 = 11 := hReflection.trans hS3
      omega

private theorem selected_widths (H J K L : Nat)
    (hJ : 9 ≤ J) (hKJ : K = J) (hLK : L = K + 1) (hJH : J = H + 1) :
    8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L := by omega

private theorem active_sixth (J : Nat) (hJ : 9 ≤ J) :
    3 < J ∧ 4 < J ∧ 5 < J := by omega

theorem actual196000_terminal100_ten_eleven_growing_ancestor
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
    (    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
        columnSum e J 5 ≤ columnSum e J 4 + 1)) := by
  have hOld := actual196000_terminal100_ten_eleven_ancestor_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  obtain ⟨a, K, e, J, b, H, hWitness⟩ := hOld.2
  refine ⟨hOld, a, K, e, J, b, H, hWitness, ?_⟩
  intro hCase
  have hSelected := hWitness.2 hCase
  have hAncestor := hSelected.2.1
  have hSRange := ancestor_fifth_range (columnSum p L 4) (columnSum a K 4)
    (columnSum e J 4) (carry (columnSum a K) (K - 4))
    (carry (columnSum a K) (K - 5)) (carry (columnSum e J) (J - 5))
    (carry (columnSum a K) 5) hAncestor.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_ha, he, hb, hHistory, hProfile, _hAge, hH6, hJH,
    hBGrow, hMapB, _hIterB, _hWholeB, _hTail⟩ := hWitness.1.1
  obtain ⟨_hK3, _hJ3, hLK, hKJ, _hMapQ, _hMapS,
    _hIterSQ, _hWholeSQ, _hQ, hS⟩ := hHistory
  have hs : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have hJ9 := width_nine (columnSum e J) J hProfile.1 hs.2.2.2.1
    hS.2.2.2.2.1 hAncestor.1 hSRange.1
  have hWidths := selected_widths H J K L hJ9 hKJ hLK hJH
  obtain ⟨h3J, h4J, h5J⟩ := active_sixth J hJ9
  have hS3Raw : nextColumns (columnSum b H) H 3 = 11 :=
    (hMapB 3 h3J).trans hAncestor.1
  have hS4Raw : 12 ≤ nextColumns (columnSum b H) H 4 ∧
      nextColumns (columnSum b H) H 4 ≤ 18 := by
    simpa only [hMapB 4 h4J] using hSRange
  have hPorts := (growing_ten_eleven_ancestor_fifth (columnSum b H) H
    (canonical_admissible _ _ _ hb) hH6 hBGrow hS3Raw hS4Raw).2
  have hB4 : columnSum b H 4 = (columnSum e J 4 - 9) +
      9 * carry (columnSum b H) (H - 4) := by
    simpa only [hMapB 4 h4J] using hPorts.2.2.2.2.2.2.1
  have hSixth : columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
      columnSum e J 5 ≤ columnSum e J 4 + 1 := by
    simpa only [hMapB 4 h4J, hMapB 5 h5J] using
      hPorts.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hSRange, hWidths, hPorts, hB4, hSixth.1, hSixth.2⟩

#print axioms actual196000_terminal100_ten_eleven_growing_ancestor
end P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor

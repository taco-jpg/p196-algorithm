import P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
import P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The exact21-input actual196 terminal100 ancestor contract is retained.
Its SAME canonical predecessor b at T-9 has head14 and two physically
identified binary carries. The entire existing three-older-predecessor
contract is attached to that SAME b, at T-10, T-11, and T-12.
No additional age, width, field, branch, or terminal premise is introduced.
The old complete maps and carry ports are retained literally.
This conditional ancestry theorem does not resolve the196 conjecture.
-/
namespace P196.Direct196Nongrowth.Earlier000Terminal100FourteenBinaryAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization DecimalPrefixObstruction
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem binary_branch (x c z : Nat)
    (h : (x = 2 ∧ c = 0 ∧ z = 0) ∨ (x = 11 ∧ c = 1 ∧ z = 1)) :
    z ≤ 1 ∧ x = 2 + 9 * z := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

private theorem growing574_binary_parameters (q : Nat → Nat) (H : Nat)
    (h : FiveSevenFourGrowingIncoming q H) :
    carry q (H - 1) ≤ 1 ∧ carry q (H - 2) ≤ 1 ∧ q 0 = 14 ∧
      q 1 = 2 + 9 * carry q (H - 1) ∧
      q 2 = 2 + 9 * carry q (H - 2) := by
  rcases h with ⟨_hc, _hw, h0, _hl, h1, h2, _hb⟩
  have hA := binary_branch (q 1) (carry q 2) (carry q (H - 1)) h1
  have hB := binary_branch (q 2) (carry q 3) (carry q (H - 2)) h2
  exact ⟨hA.1, hB.1, h0, hA.2, hB.2⟩

private theorem older_clock (T : Nat) (h : 3 ≤ T - 8) : 2 ≤ T - 9 := by omega
private theorem age_ten (T : Nat) : (T - 9) - 1 = T - 10 := by omega
private theorem age_eleven (T : Nat) : (T - 9) - 2 = T - 11 := by omega
private theorem age_twelve (T : Nat) : (T - 9) - 3 = T - 12 := by omega

theorem actual196000_terminal100_fourteen_binary_ancestry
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
    (∃ a K e J b H alpha beta,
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5) ∧
      alpha = carry (columnSum b H) (H - 1) ∧
      beta = carry (columnSum b H) (H - 2) ∧
      alpha ≤ 1 ∧ beta ≤ 1 ∧
      ((((∃ r R c C,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    alpha ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * alpha + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * alpha + 2 * beta + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2))))) := by
  have hOld := actual196000_terminal100_ancestor_incoming_growth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  obtain ⟨a, K, e, J, b, H, ha, he, hb, hHistory, hProfile,
    hAge, hH, hWidth, hPorts, hMap, hIterWidth, hIterMap, hTail⟩ := hOld.2
  have hBits := growing574_binary_parameters (columnSum b H) H hPorts
  have hChain := actual196_fourteen_binary_older_growing_ports
    (T - 9) H (carry (columnSum b H) (H - 1)) (carry (columnSum b H) (H - 2)) b
    (older_clock T hAge) hH hBits.1 hBits.2.1 hb
    hBits.2.2.1 hBits.2.2.2.1 hBits.2.2.2.2
  refine ⟨hOld, a, K, e, J, b, H,
    carry (columnSum b H) (H - 1), carry (columnSum b H) (H - 2),
    ha, he, hb, hHistory, hProfile, hAge, hH, hWidth, hPorts,
    hMap, hIterWidth, hIterMap, hTail, rfl, rfl, hBits.1, hBits.2.1, ?_⟩
  simpa only [age_ten T, age_eleven T, age_twelve T] using hChain

#print axioms actual196000_terminal100_fourteen_binary_ancestry
end P196.Direct196Nongrowth.Earlier000Terminal100FourteenBinaryAncestry

import P196.Direct196Nongrowth.Earlier000UpperB16InputAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000UpperB16InputAudit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000

example : ((9 = 6 ∧ 14 = 11 ∧ 6 = 5 ∧ 16 = 15 ∧ 1 = 0 ∧ 1 = 1) ∨
    (9 = 9 ∧ 14 = 14 ∧ 6 = 6 ∧ 16 = 16 ∧ 1 = 1 ∧ 1 = 1)) ∧
    ((14 = 13 ∧ 8 = 7 ∧ 18 = 16 ∧ 16 = 13 ∧ 0 = 1 ∧ 1 = 1 ∧ 0 = 1) ∨
    (14 = 14 ∧ 8 = 8 ∧ 18 = 17 ∧ 16 = 14 ∧ 0 = 0 ∧ 1 = 0 ∧ 0 = 0) ∨
    (14 = 14 ∧ 8 = 8 ∧ 18 = 17 ∧ 16 = 15 ∧ 0 = 0 ∧ 1 = 0 ∧ 0 = 1) ∨
    (14 = 14 ∧ 8 = 8 ∧ 18 = 18 ∧ 16 = 16 ∧ 0 = 0 ∧ 1 = 1 ∧ 0 = 0)) ∧
    ((9 = 5 ∨ 9 = 6 ∨ 9 = 9) ∧
    2 ≤ 9 ∧ 5 ≤ 9 ∧ 9 ≤ 18 ∧
    (9 = 5 → 9 = 11 + 0 ∧ 9 = 2 + 2 * 0 + 1 ∧
      9 = 5 + 4 * 0 + 2 * 1 + 0) ∧
    (9 = 6 → 9 = 13 + 0 ∧ 9 = 6 + 2 * 0 + 1) ∧
    (9 = 9 → 9 = 9 ∧ 9 = 9 ∧ 9 = 9 ∧ 0 = 0 ∧ 1 = 1 ∧ 0 = 0)) := by
  exact sixteen_b16_scalar_guard_witness

#print axioms sixteen_b16_scalar_guard_witness

example (T L K J H : Nat) (p a e b : Nat → Nat)
    (hp : Canonical (orbit 196 (T-6)) p L)
    (hcU : carry (columnSum p L) L = 0)
    (hOriginal : Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) :
    Admissible H (columnSum b H) ∧ Admissible J (columnSum e J) ∧
    Admissible K (columnSum a K) ∧ Admissible L (columnSum p L) ∧
    Admissible L (nextColumns (columnSum p L) L) ∧
    6 ≤ H ∧ 6 ≤ J ∧ 6 ≤ K ∧ 6 ≤ L ∧
    J = H + 1 ∧ K = J ∧ L = K + 1 ∧
    carry (columnSum b H) H = 1 ∧ carry (columnSum e J) J = 0 ∧
    carry (columnSum a K) K = 1 ∧ carry (columnSum p L) L = 0 ∧
    (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
    (∀ i, i < K → nextColumns (columnSum e J) J i = columnSum a K i) ∧
    (∀ i, i < L → nextColumns (columnSum a K) K i = columnSum p L i) := by
  exact original_same_upper_chain_inputs T L K J H p a e b hp hcU hOriginal

#print axioms original_same_upper_chain_inputs

import P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo

/-! SOURCE_ONLY_UNCOMPILED.
Independent input audit: no upper-chain contradiction is proved here.
The finite scalar guard witness is not an actual-orbit realization. -/
namespace P196.Direct196Nongrowth.Earlier000UpperB16InputAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000

/-- The retained scalar contracts do not turn B4=16 into reflected V5=0. -/
theorem sixteen_b16_scalar_guard_witness :
    TwelveFifthTwoProfiles 6 14 9 16 1 1 ∧
    HighFourthPorts 14 8 18 16 0 1 0 ∧
    HighSixteenFifthResult 9 9 9 9 0 1 0 := by
  decide

/-- Every map and width comes from the SAME six-witness original body. -/
theorem original_same_upper_chain_inputs
    (T L K J H : Nat) (p a e b : Nat → Nat)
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
  obtain ⟨ha,he,hb,hHistory,_hAncestor,_hAge,hH6,hJH,hGrowB,hMapB,
    _hIterB,_hWholeB,_hTail⟩ := hOriginal
  obtain ⟨_hK3,_hJ3,hLK,hKJ,hMapQ,hMapS,_hIterSQ,_hWholeSQ,hQ,hS⟩ := hHistory
  have haB : Admissible H (columnSum b H) := canonical_admissible _ _ _ hb
  have haS : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have haQ : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have haU : Admissible L (columnSum p L) := canonical_admissible _ _ _ hp
  have haV : Admissible L (nextColumns (columnSum p L) L) := by
    simpa only [nextWidth,hcU,if_true] using
      admissible_next (columnSum p L) L haU
  exact ⟨haB,haS,haQ,haU,haV,hH6,by omega,by omega,by omega,
    hJH,hKJ,hLK,hGrowB.1,hS.1,hQ.1,hcU,hMapB,hMapS,hMapQ⟩

#print axioms sixteen_b16_scalar_guard_witness
#print axioms original_same_upper_chain_inputs
end P196.Direct196Nongrowth.Earlier000UpperB16InputAudit

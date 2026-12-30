import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine; full explicit arguments: 7
example (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y)  :
  q ≠ 9 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine s t p q z y h

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even; full explicit arguments: 12
example
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hrm : r < m) (hNotNine : Q r ≠ 9)  :
  ∀ i, i < r → Q i % 2 = 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even P Q Z Y A K m r hRows hFirst hrm hNotNine

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition; full explicit arguments: 5
example (S P : Nat → Nat) (K r q : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition S P K r q) ↔ (
4 ≤ q ∧ q ≤ r ∧ 10 ≤ S q ∧ S q ≤ 14 ∧
  (∀ i, 4 ≤ i → i < q → S i ≤ 9) ∧
  (∀ i, 4 ≤ i → i ≤ q → carry S i = 0) ∧
  carry S (q + 1) = 1 ∧ backCarry S K q = 1 ∧
  backCarry S K (q + 1) ≤ 1 ∧
  P q + 20 = 2 * S q + backCarry S K (q + 1)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists; full explicit arguments: 11
example
    (S P : Nat → Nat) (K r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hReset : carry S 4 = 0)
    (hExists : ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i)  :
  ∃ q, FirstSourceReignition S P K r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists S P K r hS hNG hSP hrK hPSmall hReset hExists

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor; full explicit arguments: 12
example
    (S P : Nat → Nat) (K r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hRe : FirstSourceReignition S P K r q) (hq5 : 5 ≤ q)  :
  ((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor S P K r q hS hNG hSP hrK hPSmall hRe hq5

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows; full explicit arguments: 7
example (s t : PrefixCut) (source p q z inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows s t source p q z inner) ↔ (
(s.previousQ = 4 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 4 ∧ inner = 0 ∧
    s.qLow = 0 ∧ s.qBack = 0 ∧ s.zLow = 0 ∧ s.zBack = 0 ∧
    t.zLow = 0 ∧ t.zBack = 1) ∨
  (s.previousQ = 14 ∧ source = 14 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 1 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 0) ∨
  (s.previousQ = 18 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 9 ∧ inner = 0 ∧
    s.qLow = 1 ∧ s.qBack = 0 ∧
    ((s.zLow = 1 ∧ s.zBack = 0 ∧ t.zLow = 1 ∧ t.zBack = 0) ∨
      (s.zLow = 0 ∧ s.zBack = 1 ∧ t.zLow = 0 ∧ t.zBack = 1))) ∨
  (s.previousQ = 18 ∧ source = 13 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 0 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 1)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows; full explicit arguments: 6
example (source p q z y inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows source p q z y inner) ↔ (
(source = 11 ∧ p = 3 ∧ q = 7 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 1) ∨
  (source = 14 ∧ p = 8 ∧ q = 16 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 0) ∨
  (source = 12 ∧ p = 4 ∧ q = 8 ∧ z = 17 ∧ y = 14 ∧ inner = 0) ∨
  (source = 14 ∧ p = 8 ∧ q = 17 ∧ z = 17 ∧ y = 14 ∧ inner = 0)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement; full explicit arguments: 11
example (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement S P Q Z Y A K m j r q) ↔ (
ClassifiedExit S P Q Z Y A K m j r ∧
  FirstSourceReignition S P K r q ∧
  PrefixInvariant (samePrefixCut P Q Z Y K q) ∧
  UpperEdge (samePrefixCut P Q Z Y K q)
    (samePrefixCut P Q Z Y K (q + 1)) (P q) (Q q) (Z q) (Y q) ∧
  backCarry P K q = 0 ∧
  (∀ i, i < r → Q i % 2 = 0) ∧
  (q = 4 → S 3 = 0 ∧ P 3 = 2 ∧ Q 3 = 4 ∧
    S 4 = 10 ∧ P 4 = 0 ∧ Q 4 = 0 ∧ Z 4 = 4 ∧ Y 4 = 9) ∧
  (5 ≤ q →
    (((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 ∧ (Q (q - 1) = 14 ∨ Q (q - 1) = 18))) ∧
  (q < r → Y q = 9 ∧
    ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
      (samePrefixCut P Q Z Y K (q + 1))
      (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1))) ∧
  (q = r → Q (q - 1) = 18 ∧
    (S (q - 1) = 4 ∨ S (q - 1) = 9) ∧
    ReignitionAtExitRows (S q) (P q) (Q q) (Z q) (Y q)
      (backCarry S K (q + 1)))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit; full explicit arguments: 21
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r) (hLarge : 16 ≤ Z r)  :
  ∃ q, ReignitionRefinement S P Q Z Y A K m j r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit S P Q Z Y A K m j r hS hNG hSP hReset hStart hRows hFirst hInitial hBand hClass hLarge

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path; full explicit arguments: 0
example  :
  EarlierEdge (witnessCut 6) (witnessCut 7) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 7) (witnessCut 8) 0 0 0 9 9 ∧
    EarlierEdge (witnessCut 8) (witnessCut 9) 1 2 4 4 9 ∧
    EarlierEdge (witnessCut 9) (witnessCut 0) 0 0 0 4 9 ∧
    EarlierEdge (witnessCut 0) (witnessCut 1) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 1) localExitCut 12 4 8 17 14 ∧
    (witnessCut 7).sourceLow = 0 ∧ (witnessCut 7).sourceBack = 0 ∧
    (0 ≤ 9 ∧ 1 ≤ 9 ∧ 0 ≤ 9 ∧ 4 ≤ 9 ∧ 10 ≤ 12) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path

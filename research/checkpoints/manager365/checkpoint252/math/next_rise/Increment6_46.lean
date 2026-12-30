import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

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
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero; full explicit outer arguments: 3
example (f : Nat → Nat) (a : Nat) (hStart : f a = 0)  :
  ∀ n, (∀ i, a ≤ i → i ≤ a + n → f i ≤ 1) →
      (∀ i, a ≤ i → i ≤ a + n → f i = 0) ∨
        ∃ d, a ≤ d ∧ d < a + n ∧
          (∀ i, a ≤ i → i ≤ d → f i = 0) ∧ f (d + 1) = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero f a hStart

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt; full explicit outer arguments: 3
example (S : Nat → Nat) (d a : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt S d a) ↔ (
d < a ∧ (∀ i, d + 1 ≤ i → i ≤ a → carry S i = 0) ∧
    carry S (a + 1) = 1
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative; full explicit outer arguments: 3
example (S : Nat → Nat) (r d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative S r d) ↔ (
r ≤ d + 5 ∨ ∃ a, a ≤ d + 5 ∧ a < r ∧ NextSourceRiseAt S d a

/- The return rows cannot sustain six consecutive zero carry ports
while all five intervening actual rows remain before the SAME exit. -/
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite; full explicit outer arguments: 14
example
    (S P Q Z Y : Nat → Nat) (K r d : Nat)
    (hStart : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hDrop : carry S (d + 1) = 0)
    (hEdges : ∀ i, d < i → i < r →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, d < i → i < r → LowImagePorts S P K i)
    (hPBack : ∀ i, d < i → i ≤ r → backCarry P K i = 0)
    (hBits : ∀ i, d + 1 ≤ i → i ≤ r → carry S i ≤ 1)  :
  SourceReturnGapAlternative S r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite S P Q Z Y K r d hStart hDrop hEdges hImages hPBack hBits

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise; full explicit outer arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0)  :
  SourceReturnTransition S P Q Z Y K r d ∧
      SourceReturnGapAlternative S r d ∧
      (S d = 0 → d + 1 < r → NextSourceRiseAt S d (d + 1)) ∧
      (S d = 3 → d + 2 < r →
        S (d + 2) = 10 ∧ P (d + 2) = 0 ∧ Q (d + 2) = 0 ∧
        Z (d + 2) = 9 ∧ backCarry S K (d + 3) = 0 ∧
        ReturnPhase (samePrefixCut P Q Z Y K (d + 3)) 0 0 1 0 ∧
        NextSourceRiseAt S d (d + 2)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle; full explicit outer arguments: 0
example  :
  let C : Nat → EarlierCut := fun i =>
      match i % 4 with
      | 0 => witnessCut 0
      | 1 => witnessCut 1
      | 2 => witnessCut 2
      | _ => witnessCut 3
    let source : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 4
      | 1 => 10
      | 2 => 4
      | _ => 0
    let p : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 9
      | 1 => 0
      | 2 => 9
      | _ => 0
    let qcol : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 18
      | 1 => 0
      | 2 => 18
      | _ => 0
    (∀ i, PrefixInvariant (C i).prefix ∧ PrefixSafe (C i).prefix ∧
      (C i).prefix.previousQ % 2 = 0 ∧
      (C i).prefix.previousQ ≠ 9 ∧ (C i).prefix.pBack = 0) ∧
    (∀ i, EarlierEdge (C i) (C (i + 1)) (source i) (p i) (qcol i) 9 9) ∧
    (∀ i, carry source i = (C i).sourceLow) ∧
    (∀ n, (C (4 * n + 1)).sourceLow = 0 ∧
      (C (4 * n + 2)).sourceLow = 1 ∧
      (C (4 * n + 3)).sourceLow = 0 ∧
      (C (4 * n + 4)).sourceLow = 0 ∧
      (C (4 * n + 5)).sourceLow = 0 ∧
      (C (4 * n + 6)).sourceLow = 1) ∧
    (∀ n, NextSourceRiseAt source (4 * n + 2) (4 * n + 5)) ∧
    (∀ K m, ¬ FirstHighCut p K 3 m) ∧
    ReturnRowCases (witnessCut 2).prefix (witnessCut 3).prefix 4 9 18 9 0 ∧
    ReignitionBeforeRows (witnessCut 1).prefix (witnessCut 2).prefix 10 0 0 9 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle

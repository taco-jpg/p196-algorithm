import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase; full explicit arguments: 5
example (s : PrefixCut) (previous low zl zb : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase s previous low zl zb) ↔ (
s.previousQ = previous ∧ s.qLow = low ∧ s.zLow = zl ∧ s.zBack = zb
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases; full explicit arguments: 7
example (s t : PrefixCut) (source p q z inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases s t source p q z inner) ↔ (
s.pBack = 0 ∧ t.pBack = 0 ∧
  s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 0 ∧ t.yBack = 1 ∧
  ((source = 0 ∧ p = 2 ∧ q = 4 ∧ z = 4 ∧ inner = 1 ∧
      ReturnPhase s 0 0 1 0 ∧ s.qBack = 0 ∧ ReturnPhase t 4 0 0 0) ∨
    (source = 3 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 18 1 0 1 ∧ s.qBack = 1 ∧ ReturnPhase t 14 1 1 1) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 9 ∧ inner = 0 ∧
      s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      ((s.zLow = 1 ∧ s.zBack = 0 ∧ ReturnPhase t 18 1 1 0) ∨
        (s.zLow = 0 ∧ s.zBack = 1 ∧ ReturnPhase t 18 1 0 1))) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 14 1 1 1 ∧ s.qBack = 1 ∧ ReturnPhase t 18 1 1 0))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows; full explicit arguments: 7
example (S P Q Z Y : Nat → Nat) (K d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows S P Q Z Y K d) ↔ (
Y (d + 1) = 9 ∧
  (S d = 0 →
    S (d + 1) = 10 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 4 ∧
    carry S (d + 2) = 1 ∧ backCarry S K (d + 2) = 0 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1) ∧
  (S d = 3 →
    S (d + 1) = 4 ∧ P (d + 1) = 9 ∧ Q (d + 1) = 18 ∧ Z (d + 1) = 14 ∧
    carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 18 1 1 0) ∧
  (S d = 4 →
    (S (d + 1) = 0 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 9 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 0 ∧
      ((ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 1 0 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 1 0) ∨
        (ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1))) ∨
    (S (d + 1) = 3 ∧ P (d + 1) = 7 ∧ Q (d + 1) = 14 ∧ Z (d + 1) = 14 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 14 1 1 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition; full explicit arguments: 8
example (S P Q Z Y : Nat → Nat) (K r d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition S P Q Z Y K r d) ↔ (
ReturnRowCases (samePrefixCut P Q Z Y K d)
    (samePrefixCut P Q Z Y K (d + 1))
    (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)) ∧
  (d + 1 < r →
    ReturnSuccessorRows S P Q Z Y K d ∧
    (carry S (d + 2) = 1 ↔ S d = 0) ∧
    (carry S (d + 2) = 0 ↔ S d = 3 ∨ S d = 4))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition; full explicit arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition; full explicit arguments: 21
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hReturn : SourcePulseReturnAt S P K q d) (hdr : d < r)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hReturn hdr

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition; full explicit arguments: 0
example  :
  let s : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
    let t : EarlierCut := ⟨0, 1, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
    let u : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 0, 1, 0, 1⟩⟩
    PrefixInvariant s.prefix ∧ PrefixInvariant t.prefix ∧ PrefixInvariant u.prefix ∧
    EarlierEdge s t 0 2 4 4 9 ∧ EarlierEdge t u 10 0 0 4 9 ∧
    s.sourceLow = 1 ∧ t.sourceLow = 0 ∧ u.sourceLow = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition

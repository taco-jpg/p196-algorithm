import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows; full explicit outer arguments: 7
example (P Q Z Y A : Nat → Nat) (K i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows P Q Z Y A K i) ↔ (
Z (i + 1) = 9 ∧ Y (i + 1) = 9 ∧ A (i + 1) = 9 ∧
  P i = 8 ∧ Q i = 17 ∧ Z i = 17 ∧ Y i = 14 ∧ A i = 8 ∧
  carry P (i + 1) = 0 ∧ backCarry P K (i + 1) = 1 ∧
  carry P (i + 1 + 1) = 1 ∧
  carry Q (i + 1) = 1 ∧ carry Z (i + 1) = 1 ∧ carry Y (i + 1) = 1 ∧
  backCarry Z (K + 1) (i + 1) = 0 ∧
  backCarry Y (K + 1) (i + 1) = 0 ∧
  carry Z (i + 1 + 1) = 1 ∧ backCarry Z (K + 1) (i + 1 + 1) = 0 ∧
  carry Y (i + 1 + 1) = 1 ∧ backCarry Y (K + 1) (i + 1 + 1) = 0 ∧
  2 * (i + 1) + 1 < K ∧
  ((P (i + 1) = 10 ∧ Q (i + 1) = 1 ∧
      backCarry P K (i + 1 + 1) = 1 ∧
      carry Q (i + 1 + 1) = 0 ∧ backCarry Q K (i + 1) = 0) ∨
    (P (i + 1) = 15 ∧ Q (i + 1) = 10 ∧
      backCarry P K (i + 1 + 1) = 0 ∧
      carry Q (i + 1 + 1) = 1 ∧ backCarry Q K (i + 1) = 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows; full explicit outer arguments: 21
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hBoundary : m = j + 1) (hA8 : A j = 8) :
    EightFirstHighBoundaryRows P Q Z Y A K j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows S P Q Z Y A B G E K m V U j hRows hFirst hClass hRetained hLarge hBoundary hA8

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all; full explicit outer arguments: 22
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hA8 : A j = 8) :
    EightNinePhysicalRows A B G E V U j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge hA8

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven; full explicit outer arguments: 21
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) :
    E j ≠ 7 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven

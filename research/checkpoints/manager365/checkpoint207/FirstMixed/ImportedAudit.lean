import P196.Direct196Nongrowth.KFourUnitFourFirstMixedExitCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore

open Direct196Nongrowth.KFourUnitFourFirstMixedExitCore

set_option autoImplicit false
set_option Elab.async false

example
    (P Q Z Y A : Nat → Nat) (K a b : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (ha0 : 0 < a) (hab : a < b) (hb : b < K)
    (hCut : MixedNineCut Q Z Y K a) (hStart : Q a = 9)
    (hStop : Q b ≠ 9) :
    ∃ r, a < r ∧ r ≤ b ∧ Q r ≠ 9 ∧
      (∀ i, a ≤ i → i < r → Q i = 9) ∧
      MixedNineCut Q Z Y K r ∧ Q (r - 1) = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_transport P Q Z Y A K a b hR ha0 hab hb hCut hStart hStop

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_transport
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_transport

example
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hi0 : 0 < i) (hi : i < K)
    (hCut : MixedNineCut Q Z Y K i) (hDifferent : Q i ≠ 9) :
    FirstExitPorts Q Z Y A K i := by
  exact @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_ports P Q Z Y A K i hR hi0 hi hCut hDifferent

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_ports
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.first_exit_ports

example
    (Q Z Y A : Nat → Nat) (K i : Nat)
    (hPorts : FirstExitPorts Q Z Y A K i) (hA : A i = 9) :
    InteriorExitCells Q Z Y K i ∧
      (carry Z (i + 1) = carry Z (K - i) ∨
        carry Y (i + 1) = carry Y (K - i)) := by
  exact @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.interior_exit_correlations Q Z Y A K i hPorts hA

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.interior_exit_correlations
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.interior_exit_correlations

example
    (Q Z Y A : Nat → Nat) (K i : Nat)
    (hPorts : FirstExitPorts Q Z Y A K i)
    (hA4 : 4 ≤ A i) (hA8 : A i ≤ 8) :
    TerminalExitCells Q Z Y A K i := by
  exact @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.terminal_exit_correlations Q Z Y A K i hPorts hA4 hA8

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.terminal_exit_correlations
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.terminal_exit_correlations

example (Q Z Y : Nat → Nat) (K i : Nat)  :
    QExitSide Q Z Y K i ↔
    ((Q i ≤ 8 ∧ carry Q i = 1 ∧ carry Q (K - i) = 0 ∧
    carry Q (i + 1) = 0 ∧ Z i = Q i + 10 ∧
    carry Z i = 0 ∧ carry Z (K + 1 - i) = 1 ∧
    carry Z (i + 1) = 1 ∧ Y i = 2 * Q i + carry Z (K - i)) ∨
  (10 ≤ Q i ∧ Q i ≤ 18 ∧ carry Q i = 0 ∧ carry Q (K - i) = 1 ∧
    carry Q (i + 1) = 1 ∧ Z i + 10 = Q i ∧
    carry Z i = 1 ∧ carry Z (K + 1 - i) = 0 ∧
    carry Z (i + 1) = 0 ∧ Y i = 2 * Z i + 1 + carry Z (K - i))) := by rfl

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.QExitSide
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.QExitSide

example (Y A : Nat → Nat) (K i : Nat)  :
    YExitSide Y A K i ↔
    ((Y i ≤ 8 ∧ carry Y i = 1 ∧ carry Y (K + 1 - i) = 0 ∧
    carry Y (i + 1) = 0 ∧ A i = 2 * Y i + 1 + carry Y (K - i)) ∨
  (Y i = 9 ∧ carry Y i + carry Y (K + 1 - i) = 1 ∧
    carry Y (i + 1) = carry Y i ∧
    carry Y (K - i) = carry Y (K + 1 - i) ∧ A i = 9) ∨
  (10 ≤ Y i ∧ Y i ≤ 18 ∧ carry Y i = 0 ∧
    carry Y (K + 1 - i) = 1 ∧ carry Y (i + 1) = 1 ∧
    A i + 20 = 2 * Y i + carry Y (K - i))) := by rfl

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.YExitSide
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.YExitSide

example (Q Z Y : Nat → Nat) (K i : Nat)  :
    InteriorExitCells Q Z Y K i ↔
    ((Q i = 2 ∧ Z i = 12 ∧ Y i = 4 ∧
    carry Z (K - i) = 0 ∧ carry Y (K - i) = 0) ∨
  (Q i = 4 ∧ Z i = 14 ∧ Y i = 9 ∧ carry Z (K - i) = 1) ∨
  (Q i = 7 ∧ Z i = 17 ∧ Y i = 14 ∧
    carry Z (K - i) = 0 ∧ carry Y (K - i) = 1) ∨
  (Q i = 11 ∧ Z i = 1 ∧ Y i = 4 ∧
    carry Z (K - i) = 1 ∧ carry Y (K - i) = 0) ∨
  (Q i = 14 ∧ Z i = 4 ∧ Y i = 9 ∧ carry Z (K - i) = 0) ∨
  (Q i = 16 ∧ Z i = 6 ∧ Y i = 14 ∧
    carry Z (K - i) = 1 ∧ carry Y (K - i) = 1)) := by rfl

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.InteriorExitCells
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.InteriorExitCells

example (Q Z Y A : Nat → Nat) (K i : Nat)  :
    TerminalExitCells Q Z Y A K i ↔
    ((Y i = 1 ∧ carry Y (K - i) = 1 ∧ A i = 4 ∧
    ((Q i = 0 ∧ Z i = 10 ∧ carry Z (K - i) = 1) ∨
      (Q i = 10 ∧ Z i = 0 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 2 ∧ A i = 5 + carry Y (K - i) ∧
    ((Q i = 1 ∧ Z i = 11 ∧ carry Z (K - i) = 0) ∨
      (Q i = 10 ∧ Z i = 0 ∧ carry Z (K - i) = 1))) ∨
  (Y i = 3 ∧ A i = 7 + carry Y (K - i) ∧
    ((Q i = 1 ∧ Z i = 11 ∧ carry Z (K - i) = 1) ∨
      (Q i = 11 ∧ Z i = 1 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 12 ∧ A i = 4 + carry Y (K - i) ∧
    ((Q i = 6 ∧ Z i = 16 ∧ carry Z (K - i) = 0) ∨
      (Q i = 15 ∧ Z i = 5 ∧ carry Z (K - i) = 1))) ∨
  (Y i = 13 ∧ A i = 6 + carry Y (K - i) ∧
    ((Q i = 6 ∧ Z i = 16 ∧ carry Z (K - i) = 1) ∨
      (Q i = 16 ∧ Z i = 6 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 14 ∧ carry Y (K - i) = 0 ∧ A i = 8 ∧
    ((Q i = 7 ∧ Z i = 17 ∧ carry Z (K - i) = 0) ∨
      (Q i = 16 ∧ Z i = 6 ∧ carry Z (K - i) = 1)))) := by rfl

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.TerminalExitCells
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.TerminalExitCells

example (Q Z Y A : Nat → Nat) (K i : Nat) :
    FirstExitPorts Q Z Y A K i ↔
    (Q i ≠ 9) ∧
    (carry Q (K - 1 - i) ≤ 1) ∧
    (carry Z (K - i) ≤ 1) ∧
    (carry Y (K - i) ≤ 1) ∧
    (QExitSide Q Z Y K i) ∧
    (YExitSide Y A K i) := by
  constructor
  · intro h
    exact ⟨h.different, h.q_inner_bit, h.z_inner_bit, h.y_inner_bit, h.q_side, h.y_side⟩
  · rintro ⟨h_different, h_q_inner_bit, h_z_inner_bit, h_y_inner_bit, h_q_side, h_y_side⟩
    exact ⟨h_different, h_q_inner_bit, h_z_inner_bit, h_y_inner_bit, h_q_side, h_y_side⟩

#check @Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.FirstExitPorts
#print axioms Direct196Nongrowth.KFourUnitFourFirstMixedExitCore.FirstExitPorts

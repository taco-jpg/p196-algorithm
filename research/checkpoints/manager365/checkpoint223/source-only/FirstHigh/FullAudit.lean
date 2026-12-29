import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
set_option autoImplicit false
set_option Elab.async false

example
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < m) (hOdd : Q i % 2 = 1)
    (hij : i < j) (hjm : j < m) :
    Q j = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix P Q Z Y A K a m i j hR hFirst hi hOdd hij hjm

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix

example
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < K) (hj : j < K) (hji : j < i)
    (hRight : K - 1 - m < j) (hOdd : Q i % 2 = 1) :
    Q j = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_reflected_odd_locks_prefix P Q Z Y A K a m i j hR hFirst hi hj hji hRight hOdd

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_reflected_odd_locks_prefix

example
    (P Q Z Y A : Nat → Nat) (K a m i : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) (hi : i + 1 < K) :
    (Q i % 2 = 1 → Q (i + 1) ≠ 9 → m ≤ i + 1) ∧
    (Q i ≠ 9 → Q (i + 1) % 2 = 1 → i + m + 1 ≤ K) := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_turn_bounds P Q Z Y A K a m i hR hFirst hi

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_turn_bounds

example
    (P Q Z Y A : Nat → Nat) (K a m b : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) (hRoom : b + 2 < K)
    (hQ0 : Q b = 9) (hQ1 : Q (b + 1) = 0)
    (hQ2 : Q (b + 2) = 9) :
    m ≤ b + 1 ∧ b + m + 2 ≤ K := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.four_edge_q_window_location P Q Z Y A K a m b hR hFirst hRoom hQ0 hQ1 hQ2

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.four_edge_q_window_location

example
    (P Q Z Y A : Nat → Nat) (K a m s j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hRoom : s + 9 < K) (hAt : s + 2 = j) (hmj : m < j)
    (hQ0 : Q (s + 7) = 9) (hQ1 : Q (s + 8) = 0)
    (hQ2 : Q (s + 9) = 9) :
    m + j + 7 ≤ K ∧ 2 * m + 8 ≤ K := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.same_last_cut_q_window_room P Q Z Y A K a m s j hR hFirst hRoom hAt hmj hQ0 hQ1 hQ2

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.same_last_cut_q_window_room

example
    (P Q Z Y A : Nat → Nat) (K a m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) :
    FirstHighReflectionConstraint Q K m := by
  exact @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_reflection_constraint P Q Z Y A K a m hR hFirst

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_reflection_constraint

example (Q : Nat → Nat) (K m : Nat) :
    FirstHighReflectionConstraint Q K m ↔
    ((∀ i j, i < j → j < m → Q i % 2 = 1 → Q j = 9) ∧
     (∀ i j, j < i → i < K → K - 1 - m < j → Q i % 2 = 1 → Q j = 9) ∧
     (∀ i, i + 1 < K →
       (Q i % 2 = 1 → Q (i + 1) ≠ 9 → m ≤ i + 1) ∧
       (Q i ≠ 9 → Q (i + 1) % 2 = 1 → i + m + 1 ≤ K))) := by
  rfl

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.FirstHighReflectionConstraint

import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkTail
import P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
import Lean.PrivateName

/-! The already checked three-edge terminal[9,1,4] certificates applied to
the actual eight-cell physical right cap. The finite suffix tables and
generic window-splitting proofs are imported unchanged. This file only
supplies the actual complete opening windows, including the collar.
-/
namespace NeutralNineCap.EightBulkTail914

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEight914First" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
    `NeutralNineCap.tail914_first))

macro "existingEight914Second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
    `NeutralNineCap.tail914_second))

macro "existingEight914Check0" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
    `NeutralNineCap.tail914_check0))

macro "existingEight914Check1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
    `NeutralNineCap.tail914_check1))

macro "existingEight914Check2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
    `NeutralNineCap.tail914_check2))

macro "existingEight914OpeningEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkTail
    `NeutralNineCap.EightBulkTail.opening_edge))

macro "existingEight914EvenWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkTail
    `NeutralNineCap.EightBulkTail.opening_even_window))

macro "existingEight914OddWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkTail
    `NeutralNineCap.EightBulkTail.opening_odd_window))

/-- The first three actual windows reject a full source word ending914.
The preceding prefix is arbitrary, and all prefix carries remain those
of the same accepted rows. No new finite certificate is evaluated. -/
theorem returning_right_cap_full_root_not_tail914 (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat) :
    word 0++R 0≠P++[9,1,4] := by
  intro hroot
  have h0 := existingEight914OpeningEdge k R hk h 0 (by decide)
  have h1 := existingEight914OpeningEdge k R hk h 1 (by decide)
  have h2 := existingEight914OpeningEdge k R hk h 2 (by decide)
  have hw0 := existingEight914EvenWindow 0 (word 0++R 0) (word 1++R 1)
    (Or.inl rfl) h0
  rw [hroot] at hw0
  have hb0 : bounded (P++[9,1,4]) := by rw [←hroot]; exact h0.1
  have ht1 := even_step P [9,1,4] (word 1++R 1) 1 1 0 9 5
    (by decide) hb0 (by simp) (by simpa using hw0)
    existingEight914First existingEight914Check0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hw1 := existingEight914OddWindow 1 (word 1++R 1) (word 2++R 2)
    (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2++R 2) 0 5 (by decide) hb1
    (by simpa using hw1) existingEight914Second (existingEight914Check1 S hS)
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := existingEight914Check2 S hS
  have hw2 := existingEight914EvenWindow 2 (word 2++R 2) (word 3++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3++R 3) 1 1 0 9 2
    (by decide) hb2 hc2.1 (by simpa using hw2) [] hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

/-- Width two is covered because the retained actual bulk word ends9. -/
theorem returning_right_cap_root_not_one_four (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) : R 0≠[1,4] := by
  intro hroot
  apply returning_right_cap_full_root_not_tail914 k R hk h [0,16,5,8,3,11,14]
  rw [hroot] <;> rfl

/-- In particular no variable cap can itself have terminal[9,1,4]. -/
theorem returning_right_cap_root_not_tail914 (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat) :
    R 0≠P++[9,1,4] := by
  intro hroot
  apply returning_right_cap_full_root_not_tail914 k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_right_cap_full_root_not_tail914
#print axioms returning_right_cap_root_not_one_four
#print axioms returning_right_cap_root_not_tail914

end NeutralNineCap.EightBulkTail914

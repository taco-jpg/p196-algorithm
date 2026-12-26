import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149One50
import P196.UniformCapGluing.RightPhaseFiftyTwoPrefix141417Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Compatibility wrappers for retained source15bea. The phase52 theorem
delegates to its standalone core with the identical public statement.
The original phase49 zero50 adapter and its public statement are
unchanged. One routine private suffix bound is copied exactly, with
zero repeated mathematical credit. Pending dependencies remain
explicit; no native acceptance or selected-gate change is asserted.
-/
namespace N76RightPhaseFortyNinePrefix8149Zero50
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseFiftyFourHeadSelection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/-- Compatibility alias for the unchanged standalone phase52 obstruction. -/
theorem right228_phase52_prefix141417_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a52 : coeff (R 52) 0=14) (b52 : coeff (R 52) 1=14)
    (c52 : coeff (R 52) 2=17) : False := by
  exact N76RightPhaseFiftyTwoPrefix141417Cut.right228_phase52_prefix141417_impossible
    R h hw a52 b52 c52

/-- Original49[8,14,9] therefore has zero actual phase50 drop-three exit. -/
theorem right228_phase49_prefix8149_forces_zero50
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) :
    exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn=0 := by
  have binary :
      exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn≤1 :=
    actual_suffix_bound R h (50 : Fin 228) 3
  have choices :
      exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn=0 ∨
      exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn=1 := by omega
  rcases choices with zero | one
  · exact zero
  · have trace :=
      N76RightPhaseFortyNinePrefix8149One50.right228_phase49_prefix8149_one50_actual_carry_constraints
        R h hw a49 b49 c49 one
    exact False.elim (right228_phase52_prefix141417_impossible R h hw
      trace.2.2.2.1.1 trace.2.2.2.1.2.1 trace.2.2.2.1.2.2)

end N76RightPhaseFortyNinePrefix8149Zero50

#print axioms N76RightPhaseFortyNinePrefix8149Zero50.right228_phase52_prefix141417_impossible
#print axioms N76RightPhaseFortyNinePrefix8149Zero50.right228_phase49_prefix8149_forces_zero50

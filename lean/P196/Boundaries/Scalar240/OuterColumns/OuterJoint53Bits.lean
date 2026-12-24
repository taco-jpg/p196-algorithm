import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61

/-!
INACTIVE source draft. The JointPair input is source-pinned to its accepted
gate at eae1efde. This leaf requires its own canonical acceptance receipt
before any constructor activation.

The original natural-value encoding is little-endian: bit index i is
(value / 2^i) % 2. This consumer only projects the existing joint support;
it does not recompute the eight-edge certificate or identify cap rows.
-/
namespace W20ScalarT240.OuterJoint53Bits
open OuterJoint53To61

set_option autoImplicit false
set_option Elab.async false

def valueBit (value index : Nat) : Bool :=
  decide ((value / 2^index) % 2 = 1)

/-- The exact bit equality and its three necessary CNF clauses. -/
def BitPredicate (y z : Nat) : Prop :=
  valueBit y 2 = (valueBit z 3 || valueBit z 4) ∧
  (valueBit y 2 || !valueBit z 3) = true ∧
  (valueBit y 2 || !valueBit z 4) = true ∧
  (!valueBit y 2 || valueBit z 3 || valueBit z 4) = true

/-- Symbolic projection of the already specified fourteen joint pairs.
This is an implication, not a converse characterization of JointPair. -/
theorem joint_pair_bit_predicate (y z : Nat) (h : JointPair y z) :
    BitPredicate y z := by
  rcases h with ⟨rfl,hz⟩ | ⟨rfl,hz⟩
  · simp only [third10,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold BitPredicate <;> decide +kernel
  · simp only [third14,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold BitPredicate <;> decide +kernel

/-- The same projection on actual rows53,133,213 of the original cap.
All physical premises enter through caps_pair_domain, unchanged. -/
theorem caps_bit_predicate (width : Nat) (rows : List (List Nat))
    (hw : 3 ≤ width) (h : capsB width rows = true) (k : Fin 3) :
    BitPredicate ((rows.getD (53+80*k.val) []).getD 1 0)
      ((rows.getD (53+80*k.val) []).getD 2 0) := by
  exact joint_pair_bit_predicate _ _ (caps_pair_domain width rows hw h k)

#print axioms joint_pair_bit_predicate
#print axioms caps_bit_predicate
end W20ScalarT240.OuterJoint53Bits

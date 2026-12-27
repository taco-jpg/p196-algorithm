import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Exact component and ordering model for the new rolling32 terminal slots.
JavaScript stores a state/center-slot tuple. The unbounded Nat expression
below is used only to specify the old mathematical ordering, never as a
JavaScript Number key. None and Some 0 use distinct center slots 0 and 1. -/
namespace Agent104.DFASafety.NativeRefinements.Rolling32TupleSlots0001
set_option Elab.async false

def stateCapacity : Nat := 1158929494060800
def numberStrictLimit : Nat := 9007199254740992

structure Slot where
  state : Nat
  centerSlot : Fin 11

def before (a b : Slot) : Prop :=
  a.state < b.state ∨
    (a.state = b.state ∧ a.centerSlot.val < b.centerSlot.val)

theorem exact_capacity :
    stateCapacity = 36216546689400 * 32 := by decide +kernel

theorem states_exact_but_packed_slots_too_large :
    stateCapacity < numberStrictLimit ∧
    numberStrictLimit < stateCapacity * 11 := by
  decide +kernel

theorem tuple_before_iff_unbounded_nat_order (a b : Slot) :
    before a b ↔
      a.state * 11 + a.centerSlot.val < b.state * 11 + b.centerSlot.val := by
  have ha := a.centerSlot.isLt
  have hb := b.centerSlot.isLt
  unfold before
  omega

theorem unbounded_nat_equality_recovers_components (a b : Slot)
    (h : a.state * 11 + a.centerSlot.val =
      b.state * 11 + b.centerSlot.val) :
    a.state = b.state ∧ a.centerSlot = b.centerSlot := by
  have ha := a.centerSlot.isLt
  have hb := b.centerSlot.isLt
  constructor
  · omega
  · apply Fin.ext
    omega

theorem valid_components_below_number_limit (s : Slot)
    (h : s.state < stateCapacity) :
    s.state < numberStrictLimit ∧ s.centerSlot.val < numberStrictLimit := by
  have hs := s.centerSlot.isLt
  have hc := states_exact_but_packed_slots_too_large
  unfold numberStrictLimit at *
  omega

theorem none_and_some_zero_remain_distinct (q : Nat) :
    (q, (0 : Nat)) ≠ (q, (1 : Nat)) := by
  simp

#print axioms states_exact_but_packed_slots_too_large
#print axioms tuple_before_iff_unbounded_nat_order
#print axioms unbounded_nat_equality_recovers_components
#print axioms none_and_some_zero_remain_distinct
end Agent104.DFASafety.NativeRefinements.Rolling32TupleSlots0001

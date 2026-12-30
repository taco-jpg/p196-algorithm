import P196.N76LiteralBridge.RootDetermination
import P196.N76LiteralBridge.ShortHistory

/-! An addressed key uses no raw q entries. It consists of seven pairs of
full carry blocks starting at an odd time and one further directional block. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def words (z : Nat → Nat) := word64 (decode z)
def ShortKey (z y : Nat → Nat) (s : Nat) :=
  (∀ i, i < 7 →
    lowCarries z ((s+i)%228) = lowCarries y ((s+i)%228) ∧
    highCarries z ((s+i)%228) = highCarries y ((s+i)%228)) ∧
  (lowCarries z ((s+7)%228) = lowCarries y ((s+7)%228) ∨
    highCarries z ((s+7)%228) = highCarries y ((s+7)%228))

private theorem same_slice (a b : Nat → Nat)
    (h : ∀ j, j ≤ 64 → a j = b j) : cells a 0 65 = cells b 0 65 := by
  apply List.ext_getElem?
  intro i
  rw [lookup_cell, lookup_cell, Nat.zero_add]
  split
  next hi => rw [h _ (by omega)]
  next => rfl

theorem actual_carry_blocks (z : Nat → Nat) (h : FlatRows z) (t : Nat) :
    lowCarries z (t%228) = Low (literal t) (row (words z) t) ∧
    highCarries z (t%228) = High (literal t) (row (words z) t) := by
  have hq : First228 (words z) := flat_rows_first228 z h
  have w : Width64 (words z) :=
    fun s => word64_length _ (by rw [decode_length]; decide) (s%228)
  have h0 : qCells z 0 = words z 0 := (decoded_word z 0).symm
  have henc := (encoded_unique (words z) w hq).2.2 z h h0
  have ht : t%228 < 228 := Nat.mod_lt _ (by decide)
  have hl := read_low (words z) w (t%228) ht
  have hh := read_high (words z) w (t%228) ht
  rw [Nat.mod_mod, show (t%228)%76=t%76 by omega] at hl hh
  constructor
  · refine Eq.trans ?_ hl
    apply same_slice
    intro j hj
    exact henc _ (Nat.lt_trans (carry_address_bounds _ _ ht hj).2.1 (by decide))
  · refine Eq.trans ?_ hh
    unfold highCarries
    rw [backward_cells, backward_cells]
    apply congrArg List.reverse
    apply same_slice
    intro j hj
    exact henc _ (carry_address_bounds _ _ ht hj).2.2.2

/-- Any such key, even when crossing 227→0, uniquely determines the
entire addressed solution. The terminal direction is a disjunction. -/
theorem key_determines_all (z y : Nat → Nat) (hz : FlatRows z) (hy : FlatRows y)
    (s : Nat) (ho : s%2=1) (hk : ShortKey z y s) : ∀ i, i < 44232 → z i = y i := by
  have match7 : Seven (words z) (words y) s s := by
    intro i hi
    have e := hk.1 i hi
    rw [(actual_carry_blocks z hz (s+i)).1, (actual_carry_blocks y hy (s+i)).1,
      (actual_carry_blocks z hz (s+i)).2, (actual_carry_blocks y hy (s+i)).2] at e
    exact e
  have last := hk.2
  rw [(actual_carry_blocks z hz (s+7)).1, (actual_carry_blocks y hy (s+7)).1,
    (actual_carry_blocks z hz (s+7)).2, (actual_carry_blocks y hy (s+7)).2] at last
  have eq := (fifteen_traces (words z) (words y) (flat_rows_first228 z hz)
    (flat_rows_first228 y hy) s s rfl ho).mpr ⟨match7, last⟩
  have e := eq (228-s%228)
  unfold row words at e
  rw [show (s+(228-s%228))%228=0 by omega, decoded_word, decoded_word] at e
  exact root_determines_all z y hz hy e

#print axioms actual_carry_blocks
#print axioms key_determines_all
end N76LiteralBridge.FlatComplete

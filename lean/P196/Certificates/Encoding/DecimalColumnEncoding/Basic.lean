import Std

/-!
Exact arithmetic control for the five-bit column encoding.
This file asserts no reachability or exclusion result.
-/

namespace DecimalColumnEncoding

def carry (b : Bool) : Nat := if b then 1 else 0

def residue (x : Fin 19) (incoming outgoing : Bool) : BitVec 5 :=
  BitVec.ofNat 5 x.val + BitVec.ofNat 5 (carry incoming) -
    10 * BitVec.ofNat 5 (carry outgoing)

theorem residue_valid_iff :
    ∀ (x : Fin 19) (incoming outgoing : Bool),
      (residue x incoming outgoing).toNat ≤ 9 ↔
        (x.val + carry incoming) / 10 = carry outgoing := by
  decide +kernel

theorem residue_is_decimal_digit :
    ∀ (x : Fin 19) (incoming outgoing : Bool),
      (residue x incoming outgoing).toNat ≤ 9 →
        (residue x incoming outgoing).toNat =
          (x.val + carry incoming) % 10 := by
  decide +kernel

theorem normalized_column (x : Fin 19) (incoming outgoing : Bool)
    (h : (residue x incoming outgoing).toNat ≤ 9) :
    x.val + carry incoming =
      (residue x incoming outgoing).toNat + 10 * carry outgoing := by
  have hc := (residue_valid_iff x incoming outgoing).mp h
  rw [residue_is_decimal_digit x incoming outgoing h, ← hc]
  exact (Nat.mod_add_div _ _).symm

#print axioms residue_valid_iff
#print axioms residue_is_decimal_digit
#print axioms normalized_column

end DecimalColumnEncoding

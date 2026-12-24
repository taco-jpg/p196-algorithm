import Std

/-! Exact finite circuits used by the decimal cap candidate constructor.
These statements certify local arithmetic only; no SAT result is asserted. -/
namespace BooleanCapCircuit
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def bit (q i : Nat) : Bool := decide (q / 2^i % 2 = 1)
def value (b : Bool) : Nat := if b then 1 else 0

def bounded5 (q : Nat) : Bool :=
  (!bit q 4 || !bit q 3) && (!bit q 4 || !bit q 2) &&
    (!bit q 4 || !bit q 1 || !bit q 0)

def overflow (q : Nat) (c : Bool) : Bool :=
  bit q 4 || (bit q 3 && (bit q 2 || bit q 1 || (bit q 0 && c)))

def digit (q : Nat) (c : Bool) : Nat :=
  let e0 := bit q 0 && c
  let e1 := bit q 1 && e0
  let e2 := bit q 2 && e1
  let s1 := xor (bit q 1) e0
  let s2 := xor (bit q 2) e1
  let s3 := xor (bit q 3) e2
  let ov := overflow q c
  value (xor (bit q 0) c) +
    2*value (xor s1 ov) +
    4*value (xor (xor s2 ov) (s1 && ov)) +
    8*value (xor s3 (ov && (s2 || s1)))

def fullSum (a b : Nat) : Nat :=
  let c1 := bit a 0 && bit b 0
  let c2 := (bit a 1 && bit b 1) || ((bit a 1 || bit b 1) && c1)
  let c3 := (bit a 2 && bit b 2) || ((bit a 2 || bit b 2) && c2)
  let c4 := (bit a 3 && bit b 3) || ((bit a 3 || bit b 3) && c3)
  value (xor (bit a 0) (bit b 0)) +
    2*value (xor (xor (bit a 1) (bit b 1)) c1) +
    4*value (xor (xor (bit a 2) (bit b 2)) c2) +
    8*value (xor (xor (bit a 3) (bit b 3)) c3) + 16*value c4

theorem coefficient_bound_exact : ∀ q : Fin 32,
    bounded5 q.val = decide (q.val≤18) := by decide

theorem decimal_normalization_exact : ∀ q : Fin 19, ∀ c : Fin 2,
    digit q.val (decide (c.val=1)) = (q.val+c.val)%10 ∧
    value (overflow q.val (decide (c.val=1))) = (q.val+c.val)/10 := by decide

theorem four_bit_addition_exact : ∀ a : Fin 16, ∀ b : Fin 16,
    fullSum a.val b.val=a.val+b.val := by decide

#print axioms coefficient_bound_exact
#print axioms decimal_normalization_exact
#print axioms four_bit_addition_exact
end BooleanCapCircuit

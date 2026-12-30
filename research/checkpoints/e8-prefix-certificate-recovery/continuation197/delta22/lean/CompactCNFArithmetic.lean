import Std

/-!
Local arithmetic companion for compactCNF3255028e.
Prepared source only: no compiler or kernel invocation occurred.
These finite statements concern gates and arithmetic, not the T80
instance, its solver result, or a proof of UNSAT.
-/
namespace Rec0Rotation.CompactCNFArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

def bitValue (b : Bool) : Nat := if b then 1 else 0

def bit (n i : Nat) : Bool := decide ((n / 2 ^ i) % 2 = 1)

def xorB (a b : Bool) : Bool := (a && !b) || (!a && b)

def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  bitValue b0 + 2 * bitValue b1 + 4 * bitValue b2 + 8 * bitValue b3

def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  pack4 b0 b1 b2 b3 + 16 * bitValue b4

def andClauses (a b z : Bool) : Bool :=
  (!z || a) && (!z || b) && (z || !a || !b)

def xorClauses (a b z : Bool) : Bool :=
  (!a || !b || !z) && (a || b || !z) &&
  (a || !b || z) && (!a || b || z)

def range18 (q : Nat) : Bool :=
  (!(bit q 4) || !(bit q 3)) &&
  (!(bit q 4) || !(bit q 2)) &&
  (!(bit q 4) || !(bit q 1) || !(bit q 0))

def normalize (q : Nat) (cin : Bool) : Nat × Bool :=
  let a0 := bit q 0
  let a1 := bit q 1
  let a2 := bit q 2
  let a3 := bit q 3
  let a4 := bit q 4
  let z0 := xorB a0 cin
  let c1 := a0 && cin
  let z1 := xorB a1 c1
  let c2 := a1 && c1
  let z2 := xorB a2 c2
  let c3 := a2 && c2
  let z3 := xorB a3 c3
  let c4 := a3 && c3
  let z4 := xorB a4 c4
  let cout := z4 || (z3 && (z2 || z1))
  (pack4 z0 (xorB z1 cout)
    (xorB z2 (cout && !z1))
    (xorB z3 (cout && (z1 || z2))), cout)

def addBit (a b cin : Bool) : Bool × Bool :=
  let x := xorB a b
  (xorB x cin, (a && b) || (x && cin))

def add4 (a b : Nat) : Nat :=
  let r0 := addBit (bit a 0) (bit b 0) false
  let r1 := addBit (bit a 1) (bit b 1) r0.2
  let r2 := addBit (bit a 2) (bit b 2) r1.2
  let r3 := addBit (bit a 3) (bit b 3) r2.2
  pack5 r0.1 r1.1 r2.1 r3.1 r3.2

def double4 (a : Nat) : Nat :=
  pack5 false (bit a 0) (bit a 1) (bit a 2) (bit a 3)

theorem and_clauses_exact :
    ∀ a b z : Bool, andClauses a b z = decide (z = (a && b)) := by
  decide

theorem xor_clauses_exact :
    ∀ a b z : Bool, xorClauses a b z = decide (z = xorB a b) := by
  decide

theorem range18_exact :
    ∀ q : Fin 32, range18 q.val = decide (q.val ≤ 18) := by
  decide

theorem normalize_exact :
    ∀ q : Fin 19, ∀ cin : Bool,
      (normalize q.val cin).1 = (q.val + bitValue cin) % 10 ∧
      bitValue (normalize q.val cin).2 = (q.val + bitValue cin) / 10 := by
  decide

theorem add4_exact :
    ∀ a b : Fin 16, add4 a.val b.val = a.val + b.val := by
  decide

theorem double4_exact :
    ∀ a : Fin 16, double4 a.val = 2 * a.val := by
  decide

end Rec0Rotation.CompactCNFArithmetic

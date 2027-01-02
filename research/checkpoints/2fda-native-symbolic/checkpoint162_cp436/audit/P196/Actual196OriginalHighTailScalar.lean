import P196.Actual196OriginalHighTailScalar

open Actual196OriginalHighTailScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (a b ry rz rw : Nat) (haLo : 12≤a) (haHi : a≤15) (hb : b≤18)
    (hry : ry≤1) (hrz : rz≤1) (hrw : rw≤1)
    (hcorner : a=14 → 7≤b) :
    let p := rightTail a b ry rz rw
    p.1=12 ∨ p.1=13 ∨ p.1=11 ∧ p.2.1=18 ∧ p.2.2=18 :=
  Actual196OriginalHighTailScalar.three_nongrowing_right_restriction
    a b ry rz rw haLo haHi hb hry hrz hrw hcorner

#print axioms Actual196OriginalHighTailScalar.three_nongrowing_right_restriction

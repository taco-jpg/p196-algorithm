import P196.Direct196Nongrowth.IncomingFutureElevenNinth

open DecimalDigits Lychrel196
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ (n t : Nat) (e : Nat → Nat) (V : Nat)
    (_ : Canonical (orbit n t) e V) (_ : 9 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (_ : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (_ : ∀ i : Nat, i ≤ 6 → 9 ≤ W i)
    (_ : [columnSum e V 0,columnSum e V 1,columnSum e V 2,columnSum e V 3,columnSum e V 4,columnSum e V 5] = [10,6,9,2,2,3])
    (_ : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5,columnSum (d 0) (W 0) 6,columnSum (d 0) (W 0) 7] = [1,7,15,11,4,5,13,6])
    (_ : ∀ i : Nat, i < 9 → columnSum (d 6) (W 6) i ≤ 9) ,
    False :=
  P196.Direct196Nongrowth.IncomingFutureElevenNinth.numeric_no_eleven_five_thirteen_six

example :
  ∀ (n t : Nat) (e : Nat → Nat) (V : Nat)
    (_ : Canonical (orbit n t) e V) (_ : 9 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (_ : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (_ : ∀ i : Nat, i ≤ 6 → 9 ≤ W i)
    (_ : [columnSum e V 0,columnSum e V 1,columnSum e V 2,columnSum e V 3,columnSum e V 4,columnSum e V 5] = [10,6,9,2,2,4])
    (_ : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5,columnSum (d 0) (W 0) 6,columnSum (d 0) (W 0) 7] = [1,7,15,11,4,6,6,4])
    (_ : ∀ i : Nat, i < 9 → columnSum (d 6) (W 6) i ≤ 9) ,
    False :=
  P196.Direct196Nongrowth.IncomingFutureElevenNinth.numeric_no_eleven_six_six_four

#print axioms P196.Direct196Nongrowth.IncomingFutureElevenNinth.numeric_no_eleven_five_thirteen_six
#print axioms P196.Direct196Nongrowth.IncomingFutureElevenNinth.numeric_no_eleven_six_six_four

import P196.Direct196Nongrowth.IncomingFutureElevenEighth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : [columnSum e V 0,columnSum e V 1,columnSum e V 2,columnSum e V 3,columnSum e V 4,columnSum e V 5] = [10,6,9,2,2,3])
    (hcurrent : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5] = [1,7,15,11,4,5])
    (hs : columnSum (d 0) (W 0) 6 = 7)
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False :=
  P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_seven n t e V he hV d W hc hw hprev hcurrent hs hlow

example
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : [columnSum e V 0,columnSum e V 1,columnSum e V 2,columnSum e V 3,columnSum e V 4,columnSum e V 5] = [10,6,9,2,2,4])
    (hcurrent : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5] = [1,7,15,11,4,6])
    (hs : columnSum (d 0) (W 0) 6 = 14)
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False :=
  P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_fourteen n t e V he hV d W hc hw hprev hcurrent hs hlow

#print axioms P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_seven
#print axioms P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_fourteen

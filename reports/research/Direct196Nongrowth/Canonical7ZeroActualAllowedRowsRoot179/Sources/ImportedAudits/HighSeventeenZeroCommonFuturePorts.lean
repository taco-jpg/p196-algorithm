import P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard

set_option autoImplicit false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 12≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) :
    let N := L+3
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs f L 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 10)
      (carry s 10+carry s (N+1-1-10))
      (carry v 10+carry v (N+1-1-10)) →
     (f 10=9 ∨ f 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16 ∧
     q 10=17 ∧
     carry d 11=1 ∧ carry u 11=0 ∧ carry r 11=1 ∧ carry q 11=1 ∧
     carry s 11=1 ∧ carry s 10=1 ∧ carry v 10=1 ∧
     backCarry u N 11=0 ∧ backCarry r N 11=0)  := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_common_future_ports
    f L hf hRoom hPrefix hF7 hF8 hF9

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_common_future_ports

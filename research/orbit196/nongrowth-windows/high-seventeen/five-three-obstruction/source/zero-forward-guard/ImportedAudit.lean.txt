import P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 9≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0)  : let N := L+3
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
    d 7=8 ∧ d 8=11 ∧ u 7=17 ∧ r 7=14 ∧ q 7=9 ∧
    s 7=14 ∧ carry s 7=1 ∧ carry s 8=1 ∧
    s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     ((backCarry d N 9=0 ∧ backCarry u N 9=1 ∧ backCarry r N 9=1 ∧ s 8=4) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ s 8=5) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=1 ∧ s 8=6))) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_forward_guard_profiles f L hf hRoom hPrefix hF7 hF8

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_forward_guard_profiles

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 12≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0)  : let N := L+3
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
     (f 10=9 ∨ f 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_following_restrictions f L hf hRoom hPrefix hF7 hF8 hF9

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_following_restrictions

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 12≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0)  : let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧ Admissible (L+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry f 10=0 ∧ carry a 10=0 ∧ carry e 10=0 := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_initial_growth f L hf hRoom hPrefix hF7 hF8 hF9

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_initial_growth

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) 
    (hF10Nine : f 10=9) (hF11Cases : f 11=1 ∨ f 11=9)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_third_future_profiles f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11Cases

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_third_future_profiles

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) 
    (hF10Nine : f 10=9) (hF11Cases : f 11=1 ∨ f 11=9)   : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     (d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (L+1) 12=0 ∧ carry a 13=0 ∧
    carry f 13=backCarry f L 12 ∧
    (f 11=1 →
      ((2≤f 12 ∧ f 12≤5) ∨ (11≤f 12 ∧ f 12≤14)) ∧
      f 12+2=d 12+9*backCarry f L 12 ∧
      e 12=d 12 ∧ backCarry e (L+2) 12=0 ∧ carry e 13=0) ∧
    (f 11=9 →
      13≤f 12 ∧ f 12≤16 ∧ f 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry f L 12=1 ∧
      backCarry e (L+2) 12=1 ∧ carry e 13=1))) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_corridor f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11Cases

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_corridor

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) 
    (hF10Nine : f 10=9) (hF11Cases : f 11=1 ∨ f 11=9)    : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     14≤L ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (L+1) 12=0 ∧ carry a 13=0 ∧
    carry f 13=backCarry f L 12 ∧
    (f 11=1 →
      ((2≤f 12 ∧ f 12≤5) ∨ (11≤f 12 ∧ f 12≤14)) ∧
      f 12+2=d 12+9*backCarry f L 12 ∧
      e 12=d 12 ∧ backCarry e (L+2) 12=0 ∧ carry e 13=0) ∧
    (f 11=9 →
      13≤f 12 ∧ f 12≤16 ∧ f 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry f L 12=1 ∧
      backCarry e (L+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (f 11=1 → f 12=3 ∨ f 12=4 ∨ f 12=12 ∨ f 12=13) ∧
     (f 11=9 → f 12=14 ∨ f 12=15)) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_nine_profiles f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11Cases

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_nine_profiles

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) 
    (hF10Nine : f 10=9) (hF11Nine : f 11=9)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
      (carry s 13+carry s (N+1-1-13))
      (carry v 13+carry v (N+1-1-13)) →
     (14≤L ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (L+1) 12=0 ∧ carry a 13=0 ∧
    carry f 13=backCarry f L 12 ∧
    (f 11=1 →
      ((2≤f 12 ∧ f 12≤5) ∨ (11≤f 12 ∧ f 12≤14)) ∧
      f 12+2=d 12+9*backCarry f L 12 ∧
      e 12=d 12 ∧ backCarry e (L+2) 12=0 ∧ carry e 13=0) ∧
    (f 11=9 →
      13≤f 12 ∧ f 12≤16 ∧ f 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry f L 12=1 ∧
      backCarry e (L+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (f 11=1 → f 12=3 ∨ f 12=4 ∨ f 12=12 ∨ f 12=13) ∧
     (f 11=9 → f 12=14 ∨ f 12=15)) ∧
     (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
     (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (L+1) 13=0 ∧ backCarry e (L+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry f 14=backCarry f L 13 ∧
    (f 12=14 →
      (f 13=2 ∨ f 13=3 ∨ f 13=4 ∨
       f 13=11 ∨ f 13=12 ∨ f 13=13) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      f 13+5=d 13+9*backCarry f L 13) ∧
    (f 12=15 →
      (f 13=2 ∨ f 13=3 ∨ f 13=11 ∨ f 13=12) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      f 13+8=d 13+9*backCarry f L 13))) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_nine_corridor f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11Nine

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_nine_corridor

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) 
    (hF10Nine : f 10=9) (hF11One : f 11=1)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
      (carry s 13+carry s (N+1-1-13))
      (carry v 13+carry v (N+1-1-13)) →
     (14≤L ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (L+1) 12=0 ∧ carry a 13=0 ∧
    carry f 13=backCarry f L 12 ∧
    (f 11=1 →
      ((2≤f 12 ∧ f 12≤5) ∨ (11≤f 12 ∧ f 12≤14)) ∧
      f 12+2=d 12+9*backCarry f L 12 ∧
      e 12=d 12 ∧ backCarry e (L+2) 12=0 ∧ carry e 13=0) ∧
    (f 11=9 →
      13≤f 12 ∧ f 12≤16 ∧ f 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry f L 12=1 ∧
      backCarry e (L+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (f 11=1 → f 12=3 ∨ f 12=4 ∨ f 12=12 ∨ f 12=13) ∧
     (f 11=9 → f 12=14 ∨ f 12=15)) ∧
     (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
     (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (L+1) 13=0 ∧ backCarry e (L+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry f 14=backCarry f L 13 ∧
    ((f 12=3 ∨ f 12=12) →
      (f 13=4 ∨ f 13=5 ∨ f 13=6 ∨
       f 13=13 ∨ f 13=14 ∨ f 13=15) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      f 13+3=d 13+9*backCarry f L 13) ∧
    ((f 12=4 ∨ f 12=13) →
      (f 13=4 ∨ f 13=5 ∨ f 13=13 ∨ f 13=14) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      f 13+6=d 13+9*backCarry f L 13))) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_one_corridor f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11One

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_one_corridor

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0)
    (hF10Nine : f 10=9) (hF11One : f 11=1)
    (hF12Three : f 12=3) (hBadF13 : f 13=6 ∨ f 13=15)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
      (carry s 13+carry s (N+1-1-13))
      (carry v 13+carry v (N+1-1-13)) →
     False) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_three_six_fifteen_impossible f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11One hF12Three hBadF13

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_three_six_fifteen_impossible

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0)
    (hF10Nine : f 10=9) (hF11One : f 11=1)
    (hF12Four : f 12=4) (hF13Cases : f 13=4 ∨ f 13=13)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
      (carry s 13+carry s (N+1-1-13))
      (carry v 13+carry v (N+1-1-13)) →
     (s 14=9 ∧ v 14=9 ∧
    backCarry s (N+1) 15=0 ∧ backCarry v (N+1) 15=0 ∧
    carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=0 ∧
    carry s 15=1 ∧ carry v 15=1 ∧
    ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧
      backCarry d N 15=1 ∧ backCarry u N 15=1 ∧ backCarry r N 15=1 ∧
      backCarry q N 14=0 ∧ carry q 15=0) ∨
     (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=12 ∧
      backCarry d N 15=0 ∧ backCarry u N 15=0 ∧ backCarry r N 15=0 ∧
      backCarry q N 14=1 ∧ carry q 15=1))) ∧
     ((f 14=2 ∨ f 14=4 ∨ f 14=11 ∨ f 14=13) ∧
    (a 14=6 ∨ a 14=8) ∧ e 14=a 14+8 ∧
    d 14=a 14+3 ∧
    backCarry a (L+1) 14=0 ∧ backCarry e (L+2) 14=1 ∧
    carry a 15=0 ∧ carry e 15=1 ∧
    carry f 15=backCarry f L 14)) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_four_next_candidates f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11One hF12Four hF13Cases

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_four_next_candidates

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0)
    (hF10Nine : f 10=9) (hF11One : f 11=1)
    (hF12Four : f 12=4) (hF13Cases : f 13=5 ∨ f 13=14)  : let N := L+3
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
     _root_.Direct196Nongrowth.DoubleLowGuard (s 11)
      (carry s 11+carry s (N+1-1-11))
      (carry v 11+carry v (N+1-1-11)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
      (carry s 13+carry s (N+1-1-13))
      (carry v 13+carry v (N+1-1-13)) →
     (s 14=9 ∧ v 14=9 ∧
    backCarry s (N+1) 15=0 ∧ backCarry v (N+1) 15=0 ∧
    carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
    carry s 15=1 ∧ carry v 15=1 ∧
    ((d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧
      backCarry d N 15=0 ∧ backCarry u N 15=1 ∧ backCarry r N 15=1 ∧
      backCarry q N 14=0 ∧ carry q 15=0) ∨
     (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=12 ∧
      backCarry d N 15=1 ∧ backCarry u N 15=0 ∧ backCarry r N 15=0 ∧
      backCarry q N 14=1 ∧ carry q 15=1))) ∧
     ((f 14=2 ∨ f 14=3 ∨ f 14=11 ∨ f 14=12) ∧
    (a 14=7 ∨ a 14=8) ∧ e 14=a 14+9 ∧
    d 14=a 14+5 ∧
    backCarry a (L+1) 14=0 ∧ backCarry e (L+2) 14=1 ∧
    carry a 15=0 ∧ carry e 15=1 ∧
    carry f 15=backCarry f L 14)) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_five_fourteen_next_candidates f L hf hRoom hPrefix hF7 hF8 hF9 hF10Nine hF11One hF12Four hF13Cases

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_one_five_fourteen_next_candidates

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 9≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0)  : let N := L+3
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs f L 7=(N+1,s) ∧
    carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    carry d N=0 ∧ carry u N=0 ∧ carry r N=0 ∧ carry q N=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧
    Admissible N d ∧ Admissible N u ∧ Admissible N r ∧ Admissible N q ∧
    Admissible (N+1) s ∧ Admissible (N+1) v ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame f L hf hRoom hPrefix hF7 hF8

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame

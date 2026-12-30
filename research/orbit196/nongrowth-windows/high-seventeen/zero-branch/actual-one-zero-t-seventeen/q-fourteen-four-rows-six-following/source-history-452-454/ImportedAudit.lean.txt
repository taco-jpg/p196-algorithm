import P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

/-- Complete full13 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    ((((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (s 14=1 → s 15=0 →
    (((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14)) ∧
    (s 14=1 → s 15=0 →
    ((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1)))))) ∧
    (s 14=1 → s 15=0 →
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8))) ∧
    (s 14=1 → s 15=0 →
    ((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1))))) ∧
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8)) ∧
    (d 17=17 → 18<W ∧ e 17=9 ∧ a 17=8 ∧
    (carry e 17=0 ∧ carry e 18=0 ∧
      backCarry e (W+2) 17=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 17=1 ∧ carry a 18=0 ∧ backCarry a (W+1) 17=0) ∧
    ((a 14=5 ∧
      ((ff 17=3 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=12 ∧ carry ff 18=1 ∧ backCarry ff W 17=1))) ∨
     (a 14=14 ∧
      ((ff 17=5 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=14 ∧ carry ff 18=1 ∧ backCarry ff W 17=1)))) ∧
    (r 17=9 → 19<W ∧
    ((d 18=5 ∧ e 18=15 ∧ a 18=7) ∨
     (d 18=6 ∧ e 18=16 ∧ a 18=8)) ∧
    (carry e 19=1 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∧
    (carry d 19=0 ∧ carry u 19=1 ∧ carry q 19=1) ∧
    (11≤u 18 ∧ u 18≤14 ∧ 4≤r 18 ∧ r 18≤9 ∧
      9≤q 18 ∧ q 18≤18 ∧ s 18≤9) ∧
    (backCarry d N 18=0 ∧ backCarry u N 18=1 ∧
      backCarry r N 18=0 ∧ backCarry q N 18=1) ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=0 ∧ backCarry v (N+1) 17=0 ∧
      v 17=backCarry s (N+1) 18 ∧ carry s 19=0) ∧
    (u 18=2*d 18+1+backCarry d N 19 ∧
      r 18+20=2*u 18+1+backCarry u N 19 ∧
      q 18+10*carry r 19=2*r 18+1+backCarry r N 19 ∧
      s 18+9=q 18 ∧
      v 18+10*backCarry s (N+1) 18=
        2*s 18+backCarry s (N+1) 19) ∧
    ((a 14=5 ∧
      ((ff 18+3=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
     (a 14=14 ∧
      ((ff 18+5=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+4 ∧ carry ff 19=1 ∧ backCarry ff W 18=1)))) ∧ ff 18≤14))) ∧
    (d 17=17 → 18<W ∧
    (r 17=8 → (s 17=8 ∨ s 17=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) → 18<W ∧ q 17=18 ∧ s 17=9 ∧ v 17=9 ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=1 ∧ backCarry v (N+1) 17=1 ∧
      backCarry s (N+1) 18=1 ∧ backCarry v (N+1) 18=1) ∧
    (carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0 ∧ carry q 18=1 ∧
      backCarry d N 18=0 ∧ backCarry u N 18=0 ∧
      backCarry r N 18=1) ∧
    (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4 ∨ d 18=9) ∧
    ((d 18=1 ∧ u 18=4 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=1 ∧ u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9) ∨
      (d 18=2 ∧ u 18=5 ∧ r 18=12 ∧ q 18=5 ∧ s 18=14) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=6 ∧ s 18=15) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=7 ∧ s 18=16) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=8 ∧ s 18=17) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=14 ∧ s 18=14) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=15 ∧ s 18=15) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=16 ∧ s 18=16) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=17 ∧ s 18=17) ∨
      (d 18=4 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=9 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9)) ∧
    ((d 18=9 ∧ e 18=9 ∧ a 18=10 ∧ carry e 19=0 ∧
        carry a 19=1 ∧ backCarry a (W+1) 18=1) ∨
      ((d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
        e 18=d 18+10 ∧ carry e 19=1 ∧
        ((a 18+8=e 18 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
         (a 18=e 18+1 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1)))) ∧
    ((a 14=5 ∧ a 18+10*carry ff 19=
          ff 18+3+backCarry ff W 18) ∨
      (a 14=14 ∧ a 18+10*carry ff 19=
          ff 18+5+backCarry ff W 18)) ∧
    ((s 18=9 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=0 ∧ carry v 19=0) ∨
      (s 18=14 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∨
      (s 18=15 ∧ v 18=10+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=16 ∧ v 18=12+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=17 ∧ v 18=14+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1)) ∧
    (u 18+10*carry d 19=2*d 18+1+backCarry d N 19 ∧
      r 18+10*carry u 19=2*u 18+1+backCarry u N 19 ∧
      q 18+10*(carry r 19+1)=2*r 18+backCarry r N 19 ∧
      s 18+10*(carry q 19+1)=q 18+18+1+backCarry q N 18 ∧
      v 18+10*(carry s 19+1)=2*s 18+backCarry s (N+1) 19) ∧
    q 18≤17 ∧
    (d 18=9 → u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9 ∧ v 18=9 ∧
      carry r 19=0 ∧ backCarry r N 19=1 ∧ carry q 19=1 ∧
      backCarry q N 18=1 ∧ backCarry s (N+1) 19=1))))) ∧
    (d 17=17 → r 17=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) →
      d 18≠9 ∧
      (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4)))) ∧
    (d 17=17 → r 17=8 →
    (r 18≠9 ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
      (d 18=1 → u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9)) ∧
    (18<W ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
    e 18=d 18+10 ∧ carry e 19=1 ∧
    ((a 14=5 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((ff 18+1=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (ff 18=d 18+8 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        ((d 18=1 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (d 18=1 ∧ ff 18=18 ∧ carry ff 19=1 ∧ backCarry ff W 18=1) ∨
        (d 18=2 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1))))) ∨
    (a 14=14 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((d 18=2 ∧ ff 18=9 ∧ carry ff 19=1 ∧ backCarry ff W 18=0) ∨
        ((d 18=3 ∨ d 18=4) ∧
          ((ff 18+3=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        (((d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
          ((ff 18=d 18+6 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+15 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
        (d 18=4 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1)))))) ∧
    (ff 18=9 → carry ff 18=carry ff 19 ∧
      backCarry ff W 18=backCarry ff W 19) ∧
    (carry ff 19=0 → 19<W))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (q 18=17 → d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=0 ∧ s 19=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
    q 18≠17 ∧
    (d 18=1 → 19<W ∧ (19≤W ∧
    (u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9 ∧ v 18=9) ∧
    (e 18=11 ∧ carry e 18=0 ∧ carry e 19=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 18=0 ∧ ((a 18=3 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
      (a 18=12 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1))) ∧
    (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
      carry q 19=0 ∧ carry s 19=0 ∧ carry v 19=0) ∧
    (backCarry d N 19=1 ∧ backCarry u N 19=1 ∧
      backCarry r N 19=0 ∧ backCarry q N 19=0 ∧
      backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
    (d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=9 ∧ s 19=9 ∧ v 19=9) ∧
    (e 19=7 ∧ carry e 20=0 ∧ backCarry e (W+2) 19=0) ∧
    ((a 19=4 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
      (a 19=13 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
    (carry d 20=0 ∧ carry u 20=0 ∧ carry r 20=1 ∧
      carry q 20=0 ∧ carry s 20=0 ∧ carry v 20=0) ∧
    (backCarry d N 20=1 ∧ backCarry u N 20=1 ∧
      backCarry r N 20=0 ∧ backCarry q N 20=0 ∧
      backCarry s (N+1) 20=1 ∧ backCarry v (N+1) 20=1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (e 19+10*carry a 20=a 19+3+backCarry a (W+1) 19 ∧
      d 19+10*carry e 20=e 19+2+backCarry e (W+2) 19 ∧
      u 19+10*(carry d 20+1)=2*d 19+backCarry d N 20 ∧
      r 19+10*(carry u 20+1)=2*u 19+backCarry u N 20 ∧
      q 19+10*carry r 20=2*r 19+1+backCarry r N 20 ∧
      s 19+10*carry q 20=q 19+backCarry q N 19 ∧
      v 19+10*(carry s 20+1)=2*s 19+backCarry s (N+1) 20))) ∧
    (q 18=14 → 19<W ∧
      d 19=12 ∧ u 19=4 ∧ r 19=8 ∧ q 19=18 ∧ s 19=14 ∧
      v 19=9+backCarry s (N+1) 20 ∧ e 19=8 ∧
      ((a 19=3 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
       (a 19=12 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
      (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
        carry q 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∧
      (backCarry d N 19=1 ∧ backCarry u N 19=0 ∧
        backCarry r N 19=0 ∧ backCarry q N 19=1 ∧
        backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
      (carry d 20=1 ∧ backCarry d N 20=0 ∧
        carry u 20=0 ∧ backCarry u N 20=0 ∧
        carry r 20=0 ∧ backCarry r N 20=1 ∧
        carry q 20=1 ∧ carry s 20=1 ∧
        carry e 20=0 ∧ backCarry e (W+2) 19=0)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧
    (20<W ∧
      d 20=9 ∧ u 20=9 ∧ r 20=18 ∧ q 20=16 ∧ s 20=16 ∧
      e 20=10 ∧
      ((a 20=7 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
       (a 20=16 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
      v 20=13+backCarry s (N+1) 21 ∧
      2*backCarry s (N+1) 21+backCarry v (N+1) 21≤2 ∧
      v 19=10 ∧ carry v 20=1 ∧
      (backCarry q N 20=1 ∧ backCarry s (N+1) 20=1 ∧
        backCarry v (N+1) 20=1 ∧ backCarry e (W+2) 20=1) ∧
      (carry d 21=1 ∧ backCarry d N 21=0 ∧
        carry u 21=0 ∧ backCarry u N 21=0 ∧
        carry r 21=1 ∧ backCarry r N 21=0 ∧
        carry q 21=1 ∧ carry s 21=1 ∧ carry v 21=1 ∧
        carry e 21=1))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 21)
      (carry s 21+backCarry s (N+1) 22)
      (carry v 21+backCarry v (N+1) 22)) ∧ (21<W ∧
      (((d 21=0 ∧ u 21=1 ∧ r 21=3 ∧ q 21=7 ∧ s 21=14) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=7 ∧ q 21=16 ∧ s 21=14) ∨
    (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧ (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11 ∨ s 21=14)) ∧
      (e 21=9 ∧ carry e 22=1 ∧ backCarry e (W+2) 21=d 21 ∧ backCarry e (W+2) 22=d 21) ∧
      ((a 21=2 ∧ carry a 22=0 ∧ backCarry a (W+1) 21=0) ∨ (a 21=11 ∧ carry a 22=1 ∧ backCarry a (W+1) 21=1)) ∧
      (carry d 22=0 ∧ carry u 22=0) ∧
      (u 21=2*d 21+1+backCarry d N 22 ∧
        r 21=2*u 21+backCarry u N 22) ∧
      (((r 21=9 ∧ q 21=9) ∨ (r 21≤8 ∧ (q 21=2*r 21+1 ∨ q 21=2*r 21+2))) ∧
    ((r 21=9 ∧ q 21=9 ∧ carry r 22=1 ∧ backCarry r N 22=0) ∨
      (r 21≤8 ∧ carry r 22=0 ∧ q 21=2*r 21+1+backCarry r N 22))) ∧
      (((q 21≤8 ∧ s 21=q 21+7) ∨ (q 21=9 ∧ (s 21=6 ∨ s 21=7)) ∨ (10≤q 21 ∧ s 21+2=q 21)) ∧
    ((q 21≤8 ∧ s 21=q 21+7 ∧ carry q 22=0 ∧ backCarry q N 21=0) ∨
      (q 21=9 ∧ s 21=6+backCarry q N 21 ∧ carry q 22=1 ∧ backCarry q N 22=backCarry q N 21) ∨
      (10≤q 21 ∧ s 21+2=q 21 ∧ carry q 22=1 ∧ backCarry q N 21=1))) ∧
      ((s 21=6 ∧ v 21=13+backCarry s (N+1) 22 ∧ carry s 22=0 ∧ backCarry s (N+1) 21=0) ∨
    (s 21=9 ∧ v 21=9 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=0 ∧ backCarry s (N+1) 22=0) ∨
    (s 21=9 ∧ v 21=0 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1 ∧ backCarry s (N+1) 22=1) ∨
    (s 21=10 ∧ v 21=1+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=11 ∧ v 21=3+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=14 ∧ v 21=9+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1)) ∧
      ((v 21≤4 → carry v 22=0 ∧ backCarry v (N+1) 21=0) ∧
    (v 21=9 → carry v 22=1 ∧ backCarry v (N+1) 21=backCarry v (N+1) 22) ∧
    (13≤v 21 → carry v 22=1 ∧ backCarry v (N+1) 21=1)) ∧
      (s 21=14 → v 21=9 ∧ backCarry s (N+1) 21=1 ∧
        backCarry v (N+1) 21=0 ∧ carry s 22=1 ∧ carry v 22=1 ∧
        backCarry s (N+1) 22=0 ∧ backCarry v (N+1) 22=0) ∧
      ((s 21=6 ∨ s 21=11) →
        2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2) ∧
      ((e 21+10*carry a 22=
      a 21+7+backCarry a (W+1) 21) ∧
        (d 21+10*carry e 22=
      e 21+1+backCarry e (W+2) 21) ∧
        (u 21+10*carry d 22=
      2*d 21+1+backCarry d N 22) ∧
        (r 21+10*carry u 22=
      2*u 21+backCarry u N 22) ∧
        (q 21+10*carry r 22=
      2*r 21+1+backCarry r N 22) ∧
        (s 21+10*(carry q 22+1)=
      q 21+17+backCarry q N 21) ∧
        (v 21+10*(carry s 22+backCarry s (N+1) 21)=
      2*s 21+1+backCarry s (N+1) 22))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → d 18=1 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧ ((20<W) ∧
    (d 20=15 ∧ u 20=11) ∧
    ((r 20=2 ∧ q 20=5 ∧ s 20=14) ∨
      (r 20=2 ∧ q 20=6 ∧ s 20=15) ∨
      (r 20=3 ∧ q 20=7 ∧ s 20=16) ∨
      (r 20=3 ∧ q 20=8 ∧ s 20=17)) ∧
    (e 20=8 ∧ carry e 21=0 ∧ backCarry e (W+2) 20=0) ∧
    ((a 20=4 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
      (a 20=13 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
    (carry d 21=1 ∧ carry u 21=1 ∧ carry r 21=0 ∧
      carry q 21=0 ∧ carry s 21=1) ∧
    (backCarry d N 21=1 ∧
      r 20=2+backCarry u N 21 ∧
      q 20=2*r 20+1+backCarry r N 21 ∧
      s 20=q 20+9) ∧
    ((s 20=14 ∧ v 20=9 ∧ carry v 21=0 ∧
        backCarry s (N+1) 21=1 ∧ backCarry v (N+1) 21=1) ∨
      (s 20=15 ∧ v 20=10+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=16 ∧ v 20=12+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=17 ∧ v 20=14 ∧ carry v 21=1 ∧ backCarry s (N+1) 21=0)) ∧
    (1≤q 20) ∧
    (e 20+10*carry a 21=a 20+4+backCarry a (W+1) 20 ∧
      d 20+10*carry e 21=e 20+7+backCarry e (W+2) 20 ∧
      u 20+10*(carry d 21+1)=2*d 20+backCarry d N 21 ∧
      r 20+10*(carry u 21+1)=2*u 20+backCarry u N 21 ∧
      q 20+10*carry r 21=2*r 20+1+backCarry r N 21 ∧
      s 20+10*carry q 21=q 20+9 ∧
      v 20+10*(carry s 21+1)=2*s 20+backCarry s (N+1) 21)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    s 21≠14 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
        (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧
        (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14))) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11

/-- Complete full14 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    ((((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (s 14=1 → s 15=0 →
    (((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14)) ∧
    (s 14=1 → s 15=0 →
    ((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1)))))) ∧
    (s 14=1 → s 15=0 →
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8))) ∧
    (s 14=1 → s 15=0 →
    ((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1))))) ∧
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8)) ∧
    (d 17=17 → 18<W ∧ e 17=9 ∧ a 17=8 ∧
    (carry e 17=0 ∧ carry e 18=0 ∧
      backCarry e (W+2) 17=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 17=1 ∧ carry a 18=0 ∧ backCarry a (W+1) 17=0) ∧
    ((a 14=5 ∧
      ((ff 17=3 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=12 ∧ carry ff 18=1 ∧ backCarry ff W 17=1))) ∨
     (a 14=14 ∧
      ((ff 17=5 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=14 ∧ carry ff 18=1 ∧ backCarry ff W 17=1)))) ∧
    (r 17=9 → 19<W ∧
    ((d 18=5 ∧ e 18=15 ∧ a 18=7) ∨
     (d 18=6 ∧ e 18=16 ∧ a 18=8)) ∧
    (carry e 19=1 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∧
    (carry d 19=0 ∧ carry u 19=1 ∧ carry q 19=1) ∧
    (11≤u 18 ∧ u 18≤14 ∧ 4≤r 18 ∧ r 18≤9 ∧
      9≤q 18 ∧ q 18≤18 ∧ s 18≤9) ∧
    (backCarry d N 18=0 ∧ backCarry u N 18=1 ∧
      backCarry r N 18=0 ∧ backCarry q N 18=1) ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=0 ∧ backCarry v (N+1) 17=0 ∧
      v 17=backCarry s (N+1) 18 ∧ carry s 19=0) ∧
    (u 18=2*d 18+1+backCarry d N 19 ∧
      r 18+20=2*u 18+1+backCarry u N 19 ∧
      q 18+10*carry r 19=2*r 18+1+backCarry r N 19 ∧
      s 18+9=q 18 ∧
      v 18+10*backCarry s (N+1) 18=
        2*s 18+backCarry s (N+1) 19) ∧
    ((a 14=5 ∧
      ((ff 18+3=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
     (a 14=14 ∧
      ((ff 18+5=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+4 ∧ carry ff 19=1 ∧ backCarry ff W 18=1)))) ∧ ff 18≤14))) ∧
    (d 17=17 → 18<W ∧
    (r 17=8 → (s 17=8 ∨ s 17=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) → 18<W ∧ q 17=18 ∧ s 17=9 ∧ v 17=9 ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=1 ∧ backCarry v (N+1) 17=1 ∧
      backCarry s (N+1) 18=1 ∧ backCarry v (N+1) 18=1) ∧
    (carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0 ∧ carry q 18=1 ∧
      backCarry d N 18=0 ∧ backCarry u N 18=0 ∧
      backCarry r N 18=1) ∧
    (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4 ∨ d 18=9) ∧
    ((d 18=1 ∧ u 18=4 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=1 ∧ u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9) ∨
      (d 18=2 ∧ u 18=5 ∧ r 18=12 ∧ q 18=5 ∧ s 18=14) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=6 ∧ s 18=15) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=7 ∧ s 18=16) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=8 ∧ s 18=17) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=14 ∧ s 18=14) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=15 ∧ s 18=15) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=16 ∧ s 18=16) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=17 ∧ s 18=17) ∨
      (d 18=4 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=9 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9)) ∧
    ((d 18=9 ∧ e 18=9 ∧ a 18=10 ∧ carry e 19=0 ∧
        carry a 19=1 ∧ backCarry a (W+1) 18=1) ∨
      ((d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
        e 18=d 18+10 ∧ carry e 19=1 ∧
        ((a 18+8=e 18 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
         (a 18=e 18+1 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1)))) ∧
    ((a 14=5 ∧ a 18+10*carry ff 19=
          ff 18+3+backCarry ff W 18) ∨
      (a 14=14 ∧ a 18+10*carry ff 19=
          ff 18+5+backCarry ff W 18)) ∧
    ((s 18=9 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=0 ∧ carry v 19=0) ∨
      (s 18=14 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∨
      (s 18=15 ∧ v 18=10+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=16 ∧ v 18=12+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=17 ∧ v 18=14+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1)) ∧
    (u 18+10*carry d 19=2*d 18+1+backCarry d N 19 ∧
      r 18+10*carry u 19=2*u 18+1+backCarry u N 19 ∧
      q 18+10*(carry r 19+1)=2*r 18+backCarry r N 19 ∧
      s 18+10*(carry q 19+1)=q 18+18+1+backCarry q N 18 ∧
      v 18+10*(carry s 19+1)=2*s 18+backCarry s (N+1) 19) ∧
    q 18≤17 ∧
    (d 18=9 → u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9 ∧ v 18=9 ∧
      carry r 19=0 ∧ backCarry r N 19=1 ∧ carry q 19=1 ∧
      backCarry q N 18=1 ∧ backCarry s (N+1) 19=1))))) ∧
    (d 17=17 → r 17=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) →
      d 18≠9 ∧
      (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4)))) ∧
    (d 17=17 → r 17=8 →
    (r 18≠9 ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
      (d 18=1 → u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9)) ∧
    (18<W ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
    e 18=d 18+10 ∧ carry e 19=1 ∧
    ((a 14=5 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((ff 18+1=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (ff 18=d 18+8 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        ((d 18=1 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (d 18=1 ∧ ff 18=18 ∧ carry ff 19=1 ∧ backCarry ff W 18=1) ∨
        (d 18=2 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1))))) ∨
    (a 14=14 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((d 18=2 ∧ ff 18=9 ∧ carry ff 19=1 ∧ backCarry ff W 18=0) ∨
        ((d 18=3 ∨ d 18=4) ∧
          ((ff 18+3=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        (((d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
          ((ff 18=d 18+6 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+15 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
        (d 18=4 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1)))))) ∧
    (ff 18=9 → carry ff 18=carry ff 19 ∧
      backCarry ff W 18=backCarry ff W 19) ∧
    (carry ff 19=0 → 19<W))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (q 18=17 → d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=0 ∧ s 19=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
    q 18≠17 ∧
    (d 18=1 → 19<W ∧ (19≤W ∧
    (u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9 ∧ v 18=9) ∧
    (e 18=11 ∧ carry e 18=0 ∧ carry e 19=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 18=0 ∧ ((a 18=3 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
      (a 18=12 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1))) ∧
    (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
      carry q 19=0 ∧ carry s 19=0 ∧ carry v 19=0) ∧
    (backCarry d N 19=1 ∧ backCarry u N 19=1 ∧
      backCarry r N 19=0 ∧ backCarry q N 19=0 ∧
      backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
    (d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=9 ∧ s 19=9 ∧ v 19=9) ∧
    (e 19=7 ∧ carry e 20=0 ∧ backCarry e (W+2) 19=0) ∧
    ((a 19=4 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
      (a 19=13 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
    (carry d 20=0 ∧ carry u 20=0 ∧ carry r 20=1 ∧
      carry q 20=0 ∧ carry s 20=0 ∧ carry v 20=0) ∧
    (backCarry d N 20=1 ∧ backCarry u N 20=1 ∧
      backCarry r N 20=0 ∧ backCarry q N 20=0 ∧
      backCarry s (N+1) 20=1 ∧ backCarry v (N+1) 20=1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (e 19+10*carry a 20=a 19+3+backCarry a (W+1) 19 ∧
      d 19+10*carry e 20=e 19+2+backCarry e (W+2) 19 ∧
      u 19+10*(carry d 20+1)=2*d 19+backCarry d N 20 ∧
      r 19+10*(carry u 20+1)=2*u 19+backCarry u N 20 ∧
      q 19+10*carry r 20=2*r 19+1+backCarry r N 20 ∧
      s 19+10*carry q 20=q 19+backCarry q N 19 ∧
      v 19+10*(carry s 20+1)=2*s 19+backCarry s (N+1) 20))) ∧
    (q 18=14 → 19<W ∧
      d 19=12 ∧ u 19=4 ∧ r 19=8 ∧ q 19=18 ∧ s 19=14 ∧
      v 19=9+backCarry s (N+1) 20 ∧ e 19=8 ∧
      ((a 19=3 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
       (a 19=12 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
      (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
        carry q 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∧
      (backCarry d N 19=1 ∧ backCarry u N 19=0 ∧
        backCarry r N 19=0 ∧ backCarry q N 19=1 ∧
        backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
      (carry d 20=1 ∧ backCarry d N 20=0 ∧
        carry u 20=0 ∧ backCarry u N 20=0 ∧
        carry r 20=0 ∧ backCarry r N 20=1 ∧
        carry q 20=1 ∧ carry s 20=1 ∧
        carry e 20=0 ∧ backCarry e (W+2) 19=0)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧
    (20<W ∧
      d 20=9 ∧ u 20=9 ∧ r 20=18 ∧ q 20=16 ∧ s 20=16 ∧
      e 20=10 ∧
      ((a 20=7 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
       (a 20=16 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
      v 20=13+backCarry s (N+1) 21 ∧
      2*backCarry s (N+1) 21+backCarry v (N+1) 21≤2 ∧
      v 19=10 ∧ carry v 20=1 ∧
      (backCarry q N 20=1 ∧ backCarry s (N+1) 20=1 ∧
        backCarry v (N+1) 20=1 ∧ backCarry e (W+2) 20=1) ∧
      (carry d 21=1 ∧ backCarry d N 21=0 ∧
        carry u 21=0 ∧ backCarry u N 21=0 ∧
        carry r 21=1 ∧ backCarry r N 21=0 ∧
        carry q 21=1 ∧ carry s 21=1 ∧ carry v 21=1 ∧
        carry e 21=1))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 21)
      (carry s 21+backCarry s (N+1) 22)
      (carry v 21+backCarry v (N+1) 22)) ∧ (21<W ∧
      (((d 21=0 ∧ u 21=1 ∧ r 21=3 ∧ q 21=7 ∧ s 21=14) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=7 ∧ q 21=16 ∧ s 21=14) ∨
    (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧ (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11 ∨ s 21=14)) ∧
      (e 21=9 ∧ carry e 22=1 ∧ backCarry e (W+2) 21=d 21 ∧ backCarry e (W+2) 22=d 21) ∧
      ((a 21=2 ∧ carry a 22=0 ∧ backCarry a (W+1) 21=0) ∨ (a 21=11 ∧ carry a 22=1 ∧ backCarry a (W+1) 21=1)) ∧
      (carry d 22=0 ∧ carry u 22=0) ∧
      (u 21=2*d 21+1+backCarry d N 22 ∧
        r 21=2*u 21+backCarry u N 22) ∧
      (((r 21=9 ∧ q 21=9) ∨ (r 21≤8 ∧ (q 21=2*r 21+1 ∨ q 21=2*r 21+2))) ∧
    ((r 21=9 ∧ q 21=9 ∧ carry r 22=1 ∧ backCarry r N 22=0) ∨
      (r 21≤8 ∧ carry r 22=0 ∧ q 21=2*r 21+1+backCarry r N 22))) ∧
      (((q 21≤8 ∧ s 21=q 21+7) ∨ (q 21=9 ∧ (s 21=6 ∨ s 21=7)) ∨ (10≤q 21 ∧ s 21+2=q 21)) ∧
    ((q 21≤8 ∧ s 21=q 21+7 ∧ carry q 22=0 ∧ backCarry q N 21=0) ∨
      (q 21=9 ∧ s 21=6+backCarry q N 21 ∧ carry q 22=1 ∧ backCarry q N 22=backCarry q N 21) ∨
      (10≤q 21 ∧ s 21+2=q 21 ∧ carry q 22=1 ∧ backCarry q N 21=1))) ∧
      ((s 21=6 ∧ v 21=13+backCarry s (N+1) 22 ∧ carry s 22=0 ∧ backCarry s (N+1) 21=0) ∨
    (s 21=9 ∧ v 21=9 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=0 ∧ backCarry s (N+1) 22=0) ∨
    (s 21=9 ∧ v 21=0 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1 ∧ backCarry s (N+1) 22=1) ∨
    (s 21=10 ∧ v 21=1+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=11 ∧ v 21=3+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=14 ∧ v 21=9+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1)) ∧
      ((v 21≤4 → carry v 22=0 ∧ backCarry v (N+1) 21=0) ∧
    (v 21=9 → carry v 22=1 ∧ backCarry v (N+1) 21=backCarry v (N+1) 22) ∧
    (13≤v 21 → carry v 22=1 ∧ backCarry v (N+1) 21=1)) ∧
      (s 21=14 → v 21=9 ∧ backCarry s (N+1) 21=1 ∧
        backCarry v (N+1) 21=0 ∧ carry s 22=1 ∧ carry v 22=1 ∧
        backCarry s (N+1) 22=0 ∧ backCarry v (N+1) 22=0) ∧
      ((s 21=6 ∨ s 21=11) →
        2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2) ∧
      ((e 21+10*carry a 22=
      a 21+7+backCarry a (W+1) 21) ∧
        (d 21+10*carry e 22=
      e 21+1+backCarry e (W+2) 21) ∧
        (u 21+10*carry d 22=
      2*d 21+1+backCarry d N 22) ∧
        (r 21+10*carry u 22=
      2*u 21+backCarry u N 22) ∧
        (q 21+10*carry r 22=
      2*r 21+1+backCarry r N 22) ∧
        (s 21+10*(carry q 22+1)=
      q 21+17+backCarry q N 21) ∧
        (v 21+10*(carry s 22+backCarry s (N+1) 21)=
      2*s 21+1+backCarry s (N+1) 22))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → d 18=1 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧ ((20<W) ∧
    (d 20=15 ∧ u 20=11) ∧
    ((r 20=2 ∧ q 20=5 ∧ s 20=14) ∨
      (r 20=2 ∧ q 20=6 ∧ s 20=15) ∨
      (r 20=3 ∧ q 20=7 ∧ s 20=16) ∨
      (r 20=3 ∧ q 20=8 ∧ s 20=17)) ∧
    (e 20=8 ∧ carry e 21=0 ∧ backCarry e (W+2) 20=0) ∧
    ((a 20=4 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
      (a 20=13 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
    (carry d 21=1 ∧ carry u 21=1 ∧ carry r 21=0 ∧
      carry q 21=0 ∧ carry s 21=1) ∧
    (backCarry d N 21=1 ∧
      r 20=2+backCarry u N 21 ∧
      q 20=2*r 20+1+backCarry r N 21 ∧
      s 20=q 20+9) ∧
    ((s 20=14 ∧ v 20=9 ∧ carry v 21=0 ∧
        backCarry s (N+1) 21=1 ∧ backCarry v (N+1) 21=1) ∨
      (s 20=15 ∧ v 20=10+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=16 ∧ v 20=12+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=17 ∧ v 20=14 ∧ carry v 21=1 ∧ backCarry s (N+1) 21=0)) ∧
    (1≤q 20) ∧
    (e 20+10*carry a 21=a 20+4+backCarry a (W+1) 20 ∧
      d 20+10*carry e 21=e 20+7+backCarry e (W+2) 20 ∧
      u 20+10*(carry d 21+1)=2*d 20+backCarry d N 21 ∧
      r 20+10*(carry u 21+1)=2*u 20+backCarry u N 21 ∧
      q 20+10*carry r 21=2*r 20+1+backCarry r N 21 ∧
      s 20+10*carry q 21=q 20+9 ∧
      v 20+10*(carry s 21+1)=2*s 20+backCarry s (N+1) 21)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    s 21≠14 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
        (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧
        (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14))) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine

/-- Complete full15 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    ((((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (s 14=1 → s 15=0 →
    (((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14)) ∧
    (s 14=1 → s 15=0 →
    ((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1)))))) ∧
    (s 14=1 → s 15=0 →
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8))) ∧
    (s 14=1 → s 15=0 →
    ((((((((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
    backCarry e (W+2) 13=0 ∧
    9≤d 14 ∧ d 14≤13 ∧ u 14≤9 ∧ s 14≤9 ∧
    carry d 15=1 ∧ carry u 15=0 ∧
    v 14+10*carry s 15=2*s 14+1+backCarry s (N+1) 15 ∧
    ((d 13=12 ∧ carry r 15=0 ∧
      ((d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=9 ∧ u 14=0 ∧ r 14=1 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=2 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=10 ∧ u 14=1 ∧ r 14=3 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=10 ∧ u 14=2 ∧ r 14=5 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=11 ∧ u 14=3 ∧ r 14=6 ∧ q 14=14 ∧ s 14=6) ∨
      (d 14=11 ∧ u 14=4 ∧ r 14=8 ∧ q 14=17 ∧ s 14=9))) ∨
     (d 13=13 ∧ carry r 15=1 ∧
      ((d 14=11 ∧ u 14=4 ∧ r 14=9 ∧ q 14=0 ∧ s 14=1) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=3 ∧ s 14=4) ∨
      (d 14=12 ∧ u 14=5 ∧ r 14=11 ∧ q 14=4 ∧ s 14=5) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=12 ∧ q 14=5 ∧ s 14=6) ∨
      (d 14=12 ∧ u 14=6 ∧ r 14=13 ∧ q 14=8 ∧ s 14=9) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=0) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=14 ∧ q 14=9 ∧ s 14=1) ∨
      (d 14=13 ∧ u 14=7 ∧ r 14=15 ∧ q 14=12 ∧ s 14=4) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=13 ∧ s 14=5) ∨
      (d 14=13 ∧ u 14=8 ∧ r 14=16 ∧ q 14=14 ∧ s 14=6))))) ∧
    (ff 0=18 ∧ a 0=9 ∧ e 0=10) ∧ 14<W ∧
    (a 13=d 13 ∧ e 13+10=d 13 ∧
      carry a 14=1 ∧ backCarry a (W+1) 13=1) ∧
    ((ff 13+9=d 13 ∧ carry ff 14=0 ∧ backCarry ff W 13=0) ∨
     (ff 13=d 13 ∧ carry ff 14=1 ∧ backCarry ff W 13=1)) ∧
    e 14≤9 ∧ carry e 15=0 ∧
    d 14=e 14+e 13+backCarry e (W+2) 14 ∧
    e 14+10*(carry a 15+1)=
      a 14+d 13+1+backCarry a (W+1) 14 ∧
    a 14+10*carry ff 15+9=
      ff 14+d 13+backCarry ff W 14 ∧
    ((d 13=12 ∧
      ((d 14=9 ∧ e 14=7 ∧
        ((a 14=4 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=13 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))) ∨
       (d 14=10 ∧ e 14=8 ∧ a 14=5 ∧
        (ff 14=2 ∨ ff 14=11)) ∨
       (d 14=11 ∧ e 14=9 ∧ a 14=6 ∧
        (ff 14=3 ∨ ff 14=12)))) ∨
     (d 13=13 ∧
      ((d 14=11 ∧ e 14=8 ∧
        ((a 14=4 ∧ (ff 14=0 ∨ ff 14=9)) ∨
         (a 14=13 ∧ (ff 14=9 ∨ ff 14=18)))) ∨
       ((d 14=12 ∨ d 14=13) ∧ e 14=9 ∧
        ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10)) ∨
         (a 14=14 ∧ ff 14=9 ∧ carry ff 14=0 ∧
          carry ff 15=0 ∧ backCarry ff W 14=1 ∧ backCarry ff W 15=1))))))) ∧
    (d 13=13 ∧ d 14=13 ∧ u 14=7 ∧ r 14=14 ∧
      q 14=9 ∧ e 14=9) ∧
    (carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0) ∧
    15<W ∧ 16<W ∧
    (carry d 15=1 ∧ carry u 15=0 ∧ carry r 15=1 ∧
      carry q 15=1 ∧ carry s 15=0 ∧ carry v 15=0) ∧
    (backCarry d N 15=0 ∧ backCarry u N 15=0 ∧
      backCarry r N 15=0 ∧ backCarry q N 15=s 14 ∧
      backCarry e (W+2) 15=1 ∧ backCarry a (W+1) 15=0) ∧
    d 15≤1 ∧ e 15=d 15+10 ∧ a 15=d 15+5 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry a 16=0 ∧ carry e 16=1) ∧
    (u 15=2*d 15+1+backCarry d N 16 ∧
      r 15=2*u 15+backCarry u N 16 ∧
      q 15+10*carry r 16=2*r 15+1+backCarry r N 16 ∧
      s 15+10*(carry q 16+s 14)=q 15+9+1+s 14 ∧
      v 15+10*(carry s 16+backCarry s (N+1) 15)=
        2*s 15+backCarry s (N+1) 16) ∧
    ff 15≤16 ∧
    ((a 14=5 ∧ (ff 14=1 ∨ ff 14=10) ∧
        ((ff 15+1=a 15 ∧ carry ff 16=0 ∧ backCarry ff W 15=0) ∨
         (ff 15=a 15+8 ∧ carry ff 16=1 ∧ backCarry ff W 15=1)) ∧
        ((d 15=0 ∧ a 15=5 ∧ (ff 15=4 ∨ ff 15=13)) ∨
         (d 15=1 ∧ a 15=6 ∧ (ff 15=5 ∨ ff 15=14)))) ∨
      (a 14=14 ∧ ff 14=9 ∧ carry ff 15=0 ∧
        backCarry ff W 15=1 ∧ carry ff 16=1 ∧
        ff 15=a 15+10 ∧
        ((d 15=0 ∧ a 15=5 ∧ ff 15=15) ∨
         (d 15=1 ∧ a 15=6 ∧ ff 15=16)))) ∧
    ((s 14=0 ∧ v 14=2 ∧
      backCarry s (N+1) 15=1 ∧ backCarry v (N+1) 15=1 ∧
      ((d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=5 ∧ s 15=15) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=2 ∧ q 15=6 ∧ s 15=16) ∨
        (d 15=0 ∧ u 15=1 ∧ r 15=3 ∧ q 15=7 ∧ s 15=17) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=9) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=9)) ∧
      ((s 15=9 ∧ v 15=9 ∧ carry s 16=0 ∧ carry v 16=0 ∧
         backCarry s (N+1) 16=1 ∧ backCarry v (N+1) 16=1) ∨
       (carry s 16=1 ∧ carry v 16=1 ∧
        ((s 15=15 ∧ (v 15=10 ∨ v 15=11)) ∨
         (s 15=16 ∧ (v 15=12 ∨ v 15=13)) ∨
         (s 15=17 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∨
     (s 14=1 ∧ v 14=3 ∧ backCarry s (N+1) 15=0 ∧
      carry s 16=0 ∧
      ((d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=9 ∧ s 15=0) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=4 ∧ q 15=10 ∧ s 15=1) ∨
        (d 15=0 ∧ u 15=2 ∧ r 15=5 ∧ q 15=11 ∧ s 15=2) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=13 ∧ s 15=4) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=6 ∧ q 15=14 ∧ s 15=5) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=15 ∧ s 15=6) ∨
        (d 15=1 ∧ u 15=3 ∧ r 15=7 ∧ q 15=16 ∧ s 15=7) ∨
        (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧ s 15=0)) ∧
      v 15=2*s 15+backCarry s (N+1) 16 ∧
      ((s 15=0 ∧ (v 15=0 ∨ v 15=1)) ∨
       (s 15=1 ∧ (v 15=2 ∨ v 15=3)) ∨
       (s 15=2 ∧ v 15=4 ∧ backCarry s (N+1) 16=0) ∨
       (s 15=4 ∧ v 15=9 ∧ backCarry s (N+1) 16=1 ∧
         backCarry v (N+1) 16=1) ∨
       (s 15=5 ∧ (v 15=10 ∨ v 15=11)) ∨
       (s 15=6 ∧ (v 15=12 ∨ v 15=13)) ∨
       (s 15=7 ∧ v 15=14 ∧ backCarry s (N+1) 16=0))))) ∧
    (d 15=1 ∧ u 15=4 ∧ r 15=9 ∧ q 15=9 ∧
      s 15=0 ∧ v 15=0 ∧ a 15=6 ∧ e 15=11) ∧
    backCarry v (N+1) 15=0 ∧ 17<W ∧
    (d 16=9 ∧ u 16=9 ∧ r 16=9 ∧ q 16=9 ∧ s 16=0) ∧
    v 16=backCarry s (N+1) 17 ∧ v 16≤1 ∧
    (carry d 16=0 ∧ carry u 16=0 ∧ carry r 16=1 ∧
      carry q 16=1 ∧ carry s 16=0 ∧ carry v 16=0) ∧
    (backCarry d N 16=1 ∧ backCarry u N 16=1 ∧
      backCarry r N 16=0 ∧ backCarry q N 16=1 ∧
      backCarry s (N+1) 16=0 ∧ backCarry v (N+1) 16=0) ∧
    (carry d 17=0 ∧ carry u 17=0 ∧ carry r 17=1 ∧
      carry q 17=1 ∧ carry s 17=0 ∧ carry v 17=0) ∧
    (backCarry d N 17=1 ∧ backCarry u N 17=1 ∧
      backCarry r N 17=0 ∧ backCarry q N 17=1) ∧
    (backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1) ∧
    ((e 16=7 ∧ a 16=10 ∧ carry e 17=0 ∧
            backCarry e (W+2) 16=0 ∧ carry a 17=1 ∧
            backCarry a (W+1) 16=1) ∨
          (e 16=16 ∧ a 16=9 ∧ carry e 17=1 ∧
            backCarry e (W+2) 16=1 ∧ carry a 17=0 ∧
            backCarry a (W+1) 16=1)) ∧
    ((a 14=5 ∧ (ff 15=5 ∨ ff 15=14) ∧
            ((ff 16+5=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+4 ∧ carry ff 17=1 ∧ backCarry ff W 16=1))) ∨
          (a 14=14 ∧ ff 15=16 ∧
            ((ff 16+7=a 16 ∧ carry ff 17=0 ∧ backCarry ff W 16=0) ∨
             (ff 16=a 16+2 ∧ carry ff 17=1 ∧ backCarry ff W 16=1)))) ∧ ff 16≤14) ∧
    (9≤d 17 ∧ 9≤u 17 ∧ u 17≤14 ∧
      r 17≤9 ∧ 9≤q 17 ∧ q 17≤18 ∧ s 17≤9) ∧
    carry q 18=1 ∧
    (backCarry d N 18≤1 ∧ backCarry u N 18≤1 ∧
      backCarry r N 18≤1 ∧ backCarry q N 18≤1) ∧
    (u 17+10*(carry d 18+1)=
        2*d 17+backCarry d N 18 ∧
      r 17+10*(carry u 18+1)=
        2*u 17+backCarry u N 18 ∧
      q 17+10*carry r 18=
        2*r 17+1+backCarry r N 18 ∧
      s 17+9=q 17) ∧
    (d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17) ∧
    ((d 17=9 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=0 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=14 ∧ u 17=9 ∧ r 17=9 ∧ q 17=9 ∧ s 17=0 ∧
       carry d 18=1 ∧ carry u 18=0 ∧ carry r 18=1 ∧
       backCarry d N 18=1 ∧ backCarry u N 18=1 ∧
       backCarry r N 18=0 ∧ backCarry q N 18=1) ∨
     (d 17=16 ∧ (u 17=12 ∨ u 17=13) ∧
       4≤r 17 ∧ r 17≤7 ∧ 9≤q 17 ∧ q 17≤16 ∧ s 17≤7 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0) ∨
     (d 17=17 ∧ u 17=14 ∧
       carry d 18=1 ∧ carry u 18=1 ∧ backCarry d N 18=0 ∧
       ((r 17=8 ∧ (q 17=17 ∨ q 17=18) ∧
           (s 17=8 ∨ s 17=9) ∧ carry r 18=0 ∧
           backCarry u N 18=0) ∨
        (r 17=9 ∧ q 17=9 ∧ s 17=0 ∧ carry r 18=1 ∧
           backCarry u N 18=1 ∧ backCarry r N 18=0 ∧
           backCarry q N 18=1))))) ∧
    ((d 17=14 ∨ d 17=16 ∨ d 17=17) →
      e 16=7 ∧ a 16=10) ∧
    (d 17=14 → e 17=7 ∧ (a 17=6 ∨ a 17=15)) ∧
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8)) ∧
    (d 17=17 → 18<W ∧ e 17=9 ∧ a 17=8 ∧
    (carry e 17=0 ∧ carry e 18=0 ∧
      backCarry e (W+2) 17=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 17=1 ∧ carry a 18=0 ∧ backCarry a (W+1) 17=0) ∧
    ((a 14=5 ∧
      ((ff 17=3 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=12 ∧ carry ff 18=1 ∧ backCarry ff W 17=1))) ∨
     (a 14=14 ∧
      ((ff 17=5 ∧ carry ff 18=0 ∧ backCarry ff W 17=0) ∨
       (ff 17=14 ∧ carry ff 18=1 ∧ backCarry ff W 17=1)))) ∧
    (r 17=9 → 19<W ∧
    ((d 18=5 ∧ e 18=15 ∧ a 18=7) ∨
     (d 18=6 ∧ e 18=16 ∧ a 18=8)) ∧
    (carry e 19=1 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∧
    (carry d 19=0 ∧ carry u 19=1 ∧ carry q 19=1) ∧
    (11≤u 18 ∧ u 18≤14 ∧ 4≤r 18 ∧ r 18≤9 ∧
      9≤q 18 ∧ q 18≤18 ∧ s 18≤9) ∧
    (backCarry d N 18=0 ∧ backCarry u N 18=1 ∧
      backCarry r N 18=0 ∧ backCarry q N 18=1) ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=0 ∧ backCarry v (N+1) 17=0 ∧
      v 17=backCarry s (N+1) 18 ∧ carry s 19=0) ∧
    (u 18=2*d 18+1+backCarry d N 19 ∧
      r 18+20=2*u 18+1+backCarry u N 19 ∧
      q 18+10*carry r 19=2*r 18+1+backCarry r N 19 ∧
      s 18+9=q 18 ∧
      v 18+10*backCarry s (N+1) 18=
        2*s 18+backCarry s (N+1) 19) ∧
    ((a 14=5 ∧
      ((ff 18+3=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
     (a 14=14 ∧
      ((ff 18+5=a 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
       (ff 18=a 18+4 ∧ carry ff 19=1 ∧ backCarry ff W 18=1)))) ∧ ff 18≤14))) ∧
    (d 17=17 → 18<W ∧
    (r 17=8 → (s 17=8 ∨ s 17=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) → 18<W ∧ q 17=18 ∧ s 17=9 ∧ v 17=9 ∧
    (carry s 18=0 ∧ carry v 18=0 ∧
      backCarry s (N+1) 17=1 ∧ backCarry v (N+1) 17=1 ∧
      backCarry s (N+1) 18=1 ∧ backCarry v (N+1) 18=1) ∧
    (carry d 18=1 ∧ carry u 18=1 ∧ carry r 18=0 ∧ carry q 18=1 ∧
      backCarry d N 18=0 ∧ backCarry u N 18=0 ∧
      backCarry r N 18=1) ∧
    (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4 ∨ d 18=9) ∧
    ((d 18=1 ∧ u 18=4 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=1 ∧ u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9) ∨
      (d 18=2 ∧ u 18=5 ∧ r 18=12 ∧ q 18=5 ∧ s 18=14) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=6 ∧ s 18=15) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=13 ∧ q 18=7 ∧ s 18=16) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=8 ∧ s 18=17) ∨
      (d 18=2 ∧ u 18=6 ∧ r 18=14 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=14 ∧ s 18=14) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=17 ∧ q 18=15 ∧ s 18=15) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=16 ∧ s 18=16) ∨
      (d 18=3 ∧ u 18=8 ∧ r 18=18 ∧ q 18=17 ∧ s 18=17) ∨
      (d 18=4 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9) ∨
      (d 18=9 ∧ u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9)) ∧
    ((d 18=9 ∧ e 18=9 ∧ a 18=10 ∧ carry e 19=0 ∧
        carry a 19=1 ∧ backCarry a (W+1) 18=1) ∨
      ((d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
        e 18=d 18+10 ∧ carry e 19=1 ∧
        ((a 18+8=e 18 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
         (a 18=e 18+1 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1)))) ∧
    ((a 14=5 ∧ a 18+10*carry ff 19=
          ff 18+3+backCarry ff W 18) ∨
      (a 14=14 ∧ a 18+10*carry ff 19=
          ff 18+5+backCarry ff W 18)) ∧
    ((s 18=9 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=0 ∧ carry v 19=0) ∨
      (s 18=14 ∧ v 18=9 ∧ backCarry s (N+1) 19=1 ∧
       backCarry v (N+1) 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∨
      (s 18=15 ∧ v 18=10+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=16 ∧ v 18=12+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1) ∨
      (s 18=17 ∧ v 18=14+backCarry s (N+1) 19 ∧
       carry s 19=1 ∧ carry v 19=1)) ∧
    (u 18+10*carry d 19=2*d 18+1+backCarry d N 19 ∧
      r 18+10*carry u 19=2*u 18+1+backCarry u N 19 ∧
      q 18+10*(carry r 19+1)=2*r 18+backCarry r N 19 ∧
      s 18+10*(carry q 19+1)=q 18+18+1+backCarry q N 18 ∧
      v 18+10*(carry s 19+1)=2*s 18+backCarry s (N+1) 19) ∧
    q 18≤17 ∧
    (d 18=9 → u 18=9 ∧ r 18=9 ∧ q 18=9 ∧ s 18=9 ∧ v 18=9 ∧
      carry r 19=0 ∧ backCarry r N 19=1 ∧ carry q 19=1 ∧
      backCarry q N 18=1 ∧ backCarry s (N+1) 19=1))))) ∧
    (d 17=17 → r 17=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s 17)
      (carry s 17+backCarry s (N+1) 18)
      (carry v 17+backCarry v (N+1) 18) →
      d 18≠9 ∧
      (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4)))) ∧
    (d 17=17 → r 17=8 →
    (r 18≠9 ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
      (d 18=1 → u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9)) ∧
    (18<W ∧ (d 18=1 ∨ d 18=2 ∨ d 18=3 ∨ d 18=4) ∧
    e 18=d 18+10 ∧ carry e 19=1 ∧
    ((a 14=5 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((ff 18+1=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (ff 18=d 18+8 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        ((d 18=1 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
        (d 18=1 ∧ ff 18=18 ∧ carry ff 19=1 ∧ backCarry ff W 18=1) ∨
        (d 18=2 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1))))) ∨
    (a 14=14 ∧ ((a 18=d 18+2 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0 ∧
        ((d 18=2 ∧ ff 18=9 ∧ carry ff 19=1 ∧ backCarry ff W 18=0) ∨
        ((d 18=3 ∨ d 18=4) ∧
          ((ff 18+3=d 18 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+6 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))))) ∨
      (a 18=d 18+11 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1 ∧
        (((d 18=1 ∨ d 18=2 ∨ d 18=3) ∧
          ((ff 18=d 18+6 ∧ carry ff 19=0 ∧ backCarry ff W 18=0) ∨
           (ff 18=d 18+15 ∧ carry ff 19=1 ∧ backCarry ff W 18=1))) ∨
        (d 18=4 ∧ ff 18=9 ∧ carry ff 19=0 ∧ backCarry ff W 18=1)))))) ∧
    (ff 18=9 → carry ff 18=carry ff 19 ∧
      backCarry ff W 18=backCarry ff W 19) ∧
    (carry ff 19=0 → 19<W))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (q 18=17 → d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=0 ∧ s 19=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
    q 18≠17 ∧
    (d 18=1 → 19<W ∧ (19≤W ∧
    (u 18=4 ∧ r 18=10 ∧ q 18=0 ∧ s 18=9 ∧ v 18=9) ∧
    (e 18=11 ∧ carry e 18=0 ∧ carry e 19=1 ∧ backCarry e (W+2) 18=1) ∧
    (carry a 18=0 ∧ ((a 18=3 ∧ carry a 19=0 ∧ backCarry a (W+1) 18=0) ∨
      (a 18=12 ∧ carry a 19=1 ∧ backCarry a (W+1) 18=1))) ∧
    (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
      carry q 19=0 ∧ carry s 19=0 ∧ carry v 19=0) ∧
    (backCarry d N 19=1 ∧ backCarry u N 19=1 ∧
      backCarry r N 19=0 ∧ backCarry q N 19=0 ∧
      backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
    (d 19=9 ∧ u 19=9 ∧ r 19=9 ∧ q 19=9 ∧ s 19=9 ∧ v 19=9) ∧
    (e 19=7 ∧ carry e 20=0 ∧ backCarry e (W+2) 19=0) ∧
    ((a 19=4 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
      (a 19=13 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
    (carry d 20=0 ∧ carry u 20=0 ∧ carry r 20=1 ∧
      carry q 20=0 ∧ carry s 20=0 ∧ carry v 20=0) ∧
    (backCarry d N 20=1 ∧ backCarry u N 20=1 ∧
      backCarry r N 20=0 ∧ backCarry q N 20=0 ∧
      backCarry s (N+1) 20=1 ∧ backCarry v (N+1) 20=1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
      (carry s 19+backCarry s (N+1) 20)
      (carry v 19+backCarry v (N+1) 20)) ∧
    (e 19+10*carry a 20=a 19+3+backCarry a (W+1) 19 ∧
      d 19+10*carry e 20=e 19+2+backCarry e (W+2) 19 ∧
      u 19+10*(carry d 20+1)=2*d 19+backCarry d N 20 ∧
      r 19+10*(carry u 20+1)=2*u 19+backCarry u N 20 ∧
      q 19+10*carry r 20=2*r 19+1+backCarry r N 20 ∧
      s 19+10*carry q 20=q 19+backCarry q N 19 ∧
      v 19+10*(carry s 20+1)=2*s 19+backCarry s (N+1) 20))) ∧
    (q 18=14 → 19<W ∧
      d 19=12 ∧ u 19=4 ∧ r 19=8 ∧ q 19=18 ∧ s 19=14 ∧
      v 19=9+backCarry s (N+1) 20 ∧ e 19=8 ∧
      ((a 19=3 ∧ carry a 20=0 ∧ backCarry a (W+1) 19=0) ∨
       (a 19=12 ∧ carry a 20=1 ∧ backCarry a (W+1) 19=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s 19)
        (carry s 19+backCarry s (N+1) 20)
        (carry v 19+backCarry v (N+1) 20)) ∧
      (carry d 19=0 ∧ carry u 19=0 ∧ carry r 19=1 ∧
        carry q 19=1 ∧ carry s 19=1 ∧ carry v 19=0) ∧
      (backCarry d N 19=1 ∧ backCarry u N 19=0 ∧
        backCarry r N 19=0 ∧ backCarry q N 19=1 ∧
        backCarry s (N+1) 19=1 ∧ backCarry v (N+1) 19=1) ∧
      (carry d 20=1 ∧ backCarry d N 20=0 ∧
        carry u 20=0 ∧ backCarry u N 20=0 ∧
        carry r 20=0 ∧ backCarry r N 20=1 ∧
        carry q 20=1 ∧ carry s 20=1 ∧
        carry e 20=0 ∧ backCarry e (W+2) 19=0)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧
    (20<W ∧
      d 20=9 ∧ u 20=9 ∧ r 20=18 ∧ q 20=16 ∧ s 20=16 ∧
      e 20=10 ∧
      ((a 20=7 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
       (a 20=16 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
      v 20=13+backCarry s (N+1) 21 ∧
      2*backCarry s (N+1) 21+backCarry v (N+1) 21≤2 ∧
      v 19=10 ∧ carry v 20=1 ∧
      (backCarry q N 20=1 ∧ backCarry s (N+1) 20=1 ∧
        backCarry v (N+1) 20=1 ∧ backCarry e (W+2) 20=1) ∧
      (carry d 21=1 ∧ backCarry d N 21=0 ∧
        carry u 21=0 ∧ backCarry u N 21=0 ∧
        carry r 21=1 ∧ backCarry r N 21=0 ∧
        carry q 21=1 ∧ carry s 21=1 ∧ carry v 21=1 ∧
        carry e 21=1))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 21)
      (carry s 21+backCarry s (N+1) 22)
      (carry v 21+backCarry v (N+1) 22)) ∧ (21<W ∧
      (((d 21=0 ∧ u 21=1 ∧ r 21=3 ∧ q 21=7 ∧ s 21=14) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
    (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
    (d 21=1 ∧ u 21=3 ∧ r 21=7 ∧ q 21=16 ∧ s 21=14) ∨
    (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧ (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11 ∨ s 21=14)) ∧
      (e 21=9 ∧ carry e 22=1 ∧ backCarry e (W+2) 21=d 21 ∧ backCarry e (W+2) 22=d 21) ∧
      ((a 21=2 ∧ carry a 22=0 ∧ backCarry a (W+1) 21=0) ∨ (a 21=11 ∧ carry a 22=1 ∧ backCarry a (W+1) 21=1)) ∧
      (carry d 22=0 ∧ carry u 22=0) ∧
      (u 21=2*d 21+1+backCarry d N 22 ∧
        r 21=2*u 21+backCarry u N 22) ∧
      (((r 21=9 ∧ q 21=9) ∨ (r 21≤8 ∧ (q 21=2*r 21+1 ∨ q 21=2*r 21+2))) ∧
    ((r 21=9 ∧ q 21=9 ∧ carry r 22=1 ∧ backCarry r N 22=0) ∨
      (r 21≤8 ∧ carry r 22=0 ∧ q 21=2*r 21+1+backCarry r N 22))) ∧
      (((q 21≤8 ∧ s 21=q 21+7) ∨ (q 21=9 ∧ (s 21=6 ∨ s 21=7)) ∨ (10≤q 21 ∧ s 21+2=q 21)) ∧
    ((q 21≤8 ∧ s 21=q 21+7 ∧ carry q 22=0 ∧ backCarry q N 21=0) ∨
      (q 21=9 ∧ s 21=6+backCarry q N 21 ∧ carry q 22=1 ∧ backCarry q N 22=backCarry q N 21) ∨
      (10≤q 21 ∧ s 21+2=q 21 ∧ carry q 22=1 ∧ backCarry q N 21=1))) ∧
      ((s 21=6 ∧ v 21=13+backCarry s (N+1) 22 ∧ carry s 22=0 ∧ backCarry s (N+1) 21=0) ∨
    (s 21=9 ∧ v 21=9 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=0 ∧ backCarry s (N+1) 22=0) ∨
    (s 21=9 ∧ v 21=0 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1 ∧ backCarry s (N+1) 22=1) ∨
    (s 21=10 ∧ v 21=1+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=11 ∧ v 21=3+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1) ∨
    (s 21=14 ∧ v 21=9+backCarry s (N+1) 22 ∧ carry s 22=1 ∧ backCarry s (N+1) 21=1)) ∧
      ((v 21≤4 → carry v 22=0 ∧ backCarry v (N+1) 21=0) ∧
    (v 21=9 → carry v 22=1 ∧ backCarry v (N+1) 21=backCarry v (N+1) 22) ∧
    (13≤v 21 → carry v 22=1 ∧ backCarry v (N+1) 21=1)) ∧
      (s 21=14 → v 21=9 ∧ backCarry s (N+1) 21=1 ∧
        backCarry v (N+1) 21=0 ∧ carry s 22=1 ∧ carry v 22=1 ∧
        backCarry s (N+1) 22=0 ∧ backCarry v (N+1) 22=0) ∧
      ((s 21=6 ∨ s 21=11) →
        2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2) ∧
      ((e 21+10*carry a 22=
      a 21+7+backCarry a (W+1) 21) ∧
        (d 21+10*carry e 22=
      e 21+1+backCarry e (W+2) 21) ∧
        (u 21+10*carry d 22=
      2*d 21+1+backCarry d N 22) ∧
        (r 21+10*carry u 22=
      2*u 21+backCarry u N 22) ∧
        (q 21+10*carry r 22=
      2*r 21+1+backCarry r N 22) ∧
        (s 21+10*(carry q 22+1)=
      q 21+17+backCarry q N 21) ∧
        (v 21+10*(carry s 22+backCarry s (N+1) 21)=
      2*s 21+1+backCarry s (N+1) 22))))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → d 18=1 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 20)
      (carry s 20+backCarry s (N+1) 21)
      (carry v 20+backCarry v (N+1) 21)) ∧ ((20<W) ∧
    (d 20=15 ∧ u 20=11) ∧
    ((r 20=2 ∧ q 20=5 ∧ s 20=14) ∨
      (r 20=2 ∧ q 20=6 ∧ s 20=15) ∨
      (r 20=3 ∧ q 20=7 ∧ s 20=16) ∨
      (r 20=3 ∧ q 20=8 ∧ s 20=17)) ∧
    (e 20=8 ∧ carry e 21=0 ∧ backCarry e (W+2) 20=0) ∧
    ((a 20=4 ∧ carry a 21=0 ∧ backCarry a (W+1) 20=0) ∨
      (a 20=13 ∧ carry a 21=1 ∧ backCarry a (W+1) 20=1)) ∧
    (carry d 21=1 ∧ carry u 21=1 ∧ carry r 21=0 ∧
      carry q 21=0 ∧ carry s 21=1) ∧
    (backCarry d N 21=1 ∧
      r 20=2+backCarry u N 21 ∧
      q 20=2*r 20+1+backCarry r N 21 ∧
      s 20=q 20+9) ∧
    ((s 20=14 ∧ v 20=9 ∧ carry v 21=0 ∧
        backCarry s (N+1) 21=1 ∧ backCarry v (N+1) 21=1) ∨
      (s 20=15 ∧ v 20=10+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=16 ∧ v 20=12+backCarry s (N+1) 21 ∧ carry v 21=1) ∨
      (s 20=17 ∧ v 20=14 ∧ carry v 21=1 ∧ backCarry s (N+1) 21=0)) ∧
    (1≤q 20) ∧
    (e 20+10*carry a 21=a 20+4+backCarry a (W+1) 20 ∧
      d 20+10*carry e 21=e 20+7+backCarry e (W+2) 20 ∧
      u 20+10*(carry d 21+1)=2*d 20+backCarry d N 21 ∧
      r 20+10*(carry u 21+1)=2*u 20+backCarry u N 21 ∧
      q 20+10*carry r 21=2*r 20+1+backCarry r N 21 ∧
      s 20+10*carry q 21=q 20+9 ∧
      v 20+10*(carry s 21+1)=2*s 20+backCarry s (N+1) 21)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    s 21≠14 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11) ∨
        (d 21=1 ∧ u 21=4 ∧ r 21=9 ∧ q 21=9 ∧ s 21=6)) ∧
        (s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11)))) ∧
    (s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14))) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional

/-- Complete full16 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact hActual.2 hSHOne

/-- Complete full17 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact hActual.2 hSHOne hSKZero

/-- Complete full18 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero hDT
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact hActual.2 hSHOne hSKZero hDT

/-- Complete full19 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero hDT hRT
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact hActual.2 hSHOne hSKZero hDT hRT

/-- Complete full20 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 →
    (r 21≠9 ∧
      (((d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9) ∨
        (d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10) ∨
        (d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11)) ∧
        (r 21=4 ∨ r 21=5 ∨ r 21=6) ∧
        (s 21=6 → d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9))) ∧
    (s 21=6 → (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero hDT hRT hQX
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact hActual.2 hSHOne hSKZero hDT hRT hQX

/-- Complete full21 application; all returned selections remain explicit. -/
example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    v 11=9 → q 14=9 →
    s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=14 → s 21=6 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ∧
    (22≤W ∧
    (d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧
      s 21=6 ∧ a 21=11 ∧ e 21=9) ∧
    (d 22=11 ∧ u 22=2 ∧ r 22=4 ∧ q 22=9 ∧
      s 22=9 ∧ e 22=1 ∧ a 22=9) ∧
    (carry d 22=0 ∧ carry u 22=0 ∧ carry r 22=0 ∧
      carry q 22=1 ∧ carry s 22=0 ∧ carry v 22=1 ∧
      carry e 22=1 ∧ carry a 22=1) ∧
    (backCarry d N 22=1 ∧ backCarry u N 22=0 ∧
      backCarry r N 22=0 ∧ backCarry q N 22=0 ∧
      backCarry e (W+2) 22=0 ∧ backCarry a (W+1) 22=0) ∧
    (carry d 23=1 ∧ carry u 23=0 ∧ carry r 23=0 ∧
      carry q 23=1 ∧ carry s 23=0 ∧ carry v 23=1 ∧
      carry e 23=0 ∧ carry a 23=1) ∧
    (backCarry d N 23=0 ∧ backCarry u N 23=0 ∧
      backCarry r N 23=1 ∧ backCarry q N 23=0 ∧
      backCarry a (W+1) 23=0) ∧
    (backCarry e (W+2) 23≤1 ∧ backCarry v (N+1) 23≤1) ∧
    2*backCarry s (N+1) 22+backCarry v (N+1) 22≤2 ∧
    v 21=13+backCarry s (N+1) 22 ∧
    ((backCarry s (N+1) 22=0 ∧ backCarry s (N+1) 23=0 ∧
        v 22=18 ∧ backCarry v (N+1) 22=1 ∧ v 21=13) ∨
      (backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
        v 22=9 ∧ backCarry v (N+1) 22=0 ∧
        backCarry v (N+1) 23=0 ∧ v 21=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ backCarry s (N+1) 23=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s 22)
      (carry s 22+backCarry s (N+1) 23)
      (carry v 22+backCarry v (N+1) 23)) ↔ v 22=9) ∧
    (e 22+10*carry a 23=a 22+2+backCarry a (W+1) 22 ∧
      d 22+10*carry e 23=e 22+10 ∧
      u 22+10*(carry d 23+1)=2*d 22+backCarry d N 23 ∧
      r 22+10*carry u 23=2*u 22+backCarry u N 23 ∧
      q 22+10*carry r 23=2*r 22+backCarry r N 23 ∧
      s 22+10*carry q 23=q 22+10 ∧
      v 22+10*(carry s 23+backCarry s (N+1) 22)=
        2*s 22+backCarry s (N+1) 23)) ∧
    (v 22=9 ∧ backCarry s (N+1) 22=1 ∧ backCarry s (N+1) 23=1 ∧
      backCarry v (N+1) 22=0 ∧ backCarry v (N+1) 23=0 ∧ v 21=14) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero hDT hRT hQX hKSix
  have hActual := P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact (hActual.2 hSHOne hSKZero hDT hRT hQX).2 hKSix

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenFourRowsSixFollowing.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following

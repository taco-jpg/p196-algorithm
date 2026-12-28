import P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroNextColumnUpstream

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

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
    (((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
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
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroNextColumnUpstream.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_next_column_upstream
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional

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
    s 14=1 → s 15=0 →
    (((((14<W+2 ∧ e 13≤3 ∧ carry e 14=0 ∧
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
    ((d 17=16 ∨ d 17=17) → e 17=9 ∧ a 17=8) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hVNine hQExceptional hSHOne hSKZero
  have hActual :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroNextColumnUpstream.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_next_column_upstream
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional
  exact ⟨hActual.1.2 hSHOne hSKZero,hActual.2 hSHOne hSKZero⟩

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroNextColumnUpstream.actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_next_column_upstream

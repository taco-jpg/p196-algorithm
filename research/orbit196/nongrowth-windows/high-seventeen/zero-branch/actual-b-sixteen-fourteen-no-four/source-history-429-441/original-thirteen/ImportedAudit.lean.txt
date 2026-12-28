import P196.Direct196Nongrowth.HighSeventeenZeroActualBSixteenFourteenNoFour

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_actual_high_seventeen_zero_b_sixteen_fourteen_no_four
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
    q 11=11 → d 13=16 → q 13=14 →
    ((((a (10+3)=d (10+3) ∧
    ((ff (10+2)=9 ∧ backCarry ff W (10+2)=0 ∧ carry ff (10+3)=0 ∧
      10+3<W ∧ d (10+3)=ff (10+3)+9 ∧
      (ff (10+3)=6 ∨ ff (10+3)=7 ∨ ff (10+3)=8) ∧
      carry ff (10+4)=0 ∧ 10+4<W) ∨
     (ff (10+2)=18 ∧ backCarry ff W (10+2)=1 ∧ carry ff (10+3)=1)) ∧
    (carry s (10+2)=1 ∧ carry s (10+3)=1 ∧
      backCarry s (W+4) (10+1)=1 ∧ backCarry s (W+4) (10+2)=1 ∧
      v (10+2)=3+backCarry s (W+4) (10+3) ∧ 3≤v (10+2) ∧ v (10+2)≤4 ∧
      carry v (10+2)=0 ∧ carry v (10+3)=0 ∧
      backCarry v (W+4) (10+1)=0 ∧ backCarry v (W+4) (10+2)=0) ∧
    (carry d (10+3)=0 ∧ carry u (10+3)=0 ∧ carry r (10+3)=0 ∧ carry q (10+3)=1 ∧
      backCarry d (W+3) (10+3)=1 ∧ backCarry u (W+3) (10+3)=1 ∧
      backCarry r (W+3) (10+3)=0 ∧ backCarry q (W+3) (10+2)=1) ∧
    ((d (10+3)=15 ∨ d (10+3)=16 ∨ d (10+3)=17) ∧
      carry d (10+4)=1 ∧ carry u (10+4)=1 ∧ carry r (10+4)=0 ∧
      u (10+3)+20=2*d (10+3)+backCarry d (W+3) (10+4) ∧
      r (10+3)+20=2*u (10+3)+backCarry u (W+3) (10+4) ∧
      q (10+3)=2*r (10+3)+backCarry r (W+3) (10+4) ∧
      backCarry q (W+3) (10+3)=carry q (10+4) ∧
      s (10+3)+9*carry q (10+4)=q (10+3)+9 ∧
      (q (10+3)=9 → backCarry q (W+3) (10+4)=1)) ∧
    ((d (10+3)=15 ∧ u (10+3)=10 ∧
      ((r (10+3)=0 ∧ ((q (10+3)=0 ∧ s (10+3)=9) ∨ (q (10+3)=1 ∧ s (10+3)=10))) ∨
       (r (10+3)=1 ∧ q (10+3)=2 ∧ s (10+3)=11))) ∨
     (d (10+3)=15 ∧ u (10+3)=11 ∧
      ((r (10+3)=2 ∧ q (10+3)=5 ∧ s (10+3)=14) ∨
       (r (10+3)=3 ∧ ((q (10+3)=6 ∧ s (10+3)=15) ∨ (q (10+3)=7 ∧ s (10+3)=16))))) ∨
     (d (10+3)=16 ∧ u (10+3)=12 ∧
      ((r (10+3)=4 ∧ q (10+3)=9 ∧ s (10+3)=9) ∨
       (r (10+3)=5 ∧ ((q (10+3)=10 ∧ s (10+3)=10) ∨ (q (10+3)=11 ∧ s (10+3)=11))))) ∨
     (d (10+3)=16 ∧ u (10+3)=13 ∧ r (10+3)=7 ∧
      ((q (10+3)=14 ∧ s (10+3)=14) ∨ (q (10+3)=15 ∧ s (10+3)=15))) ∨
     (d (10+3)=17 ∧ u (10+3)=14 ∧ r (10+3)=8 ∧ q (10+3)=16 ∧ s (10+3)=16)) ∧
    (carry s (10+4)=1 ∧
    v (10+3)+10*(1+backCarry s (W+4) (10+3))=2*s (10+3)+1+backCarry s (W+4) (10+4) ∧
    ((s (10+3)=9 ∧ backCarry s (W+4) (10+3)=0 ∧ backCarry s (W+4) (10+4)=0 ∧
      v (10+3)=9 ∧ carry v (10+4)=0 ∧ backCarry v (W+4) (10+3)=1 ∧
      backCarry v (W+4) (10+4)=1) ∨
     (s (10+3)=9 ∧ backCarry s (W+4) (10+3)=1 ∧ backCarry s (W+4) (10+4)=1 ∧
      v (10+3)=0 ∧ carry v (10+4)=0 ∧ backCarry v (W+4) (10+3)=0) ∨
     ((s (10+3)=10 ∨ s (10+3)=11) ∧ backCarry s (W+4) (10+3)=1 ∧
      1≤v (10+3) ∧ v (10+3)≤4 ∧ carry v (10+4)=0 ∧ backCarry v (W+4) (10+3)=0) ∨
     (s (10+3)=14 ∧ backCarry s (W+4) (10+3)=1 ∧
      v (10+3)=9+backCarry s (W+4) (10+4) ∧
      carry v (10+4)=backCarry s (W+4) (10+4) ∧ backCarry v (W+4) (10+3)=1 ∧
      (backCarry s (W+4) (10+4)=0 → backCarry v (W+4) (10+4)=1)) ∨
     ((s (10+3)=15 ∨ s (10+3)=16) ∧ backCarry s (W+4) (10+3)=1 ∧
      11≤v (10+3) ∧ v (10+3)≤14 ∧ carry v (10+4)=1 ∧ backCarry v (W+4) (10+3)=1)))) ∧

    10+4<W ∧
    (a (10+3)=16 ∧ e (10+3)=6) ∧
    ((ff (10+3)=7 ∧ carry ff (10+4)=0 ∧ backCarry ff W (10+3)=0) ∨
     (ff (10+3)=16 ∧ carry ff (10+4)=1 ∧ backCarry ff W (10+3)=1)) ∧
    a (10+4)=e (10+4)+2 ∧
    ((ff (10+4)+7=a (10+4) ∧ carry ff (10+5)=0 ∧ backCarry ff W (10+4)=0 ∧ 10+5<W) ∨
     (ff (10+4)=a (10+4)+2 ∧ carry ff (10+5)=1 ∧ backCarry ff W (10+4)=1)) ∧
    (carry a (10+4)=1 ∧ carry e (10+4)=0 ∧
     carry d (10+4)=1 ∧ carry u (10+4)=1 ∧ carry r (10+4)=0 ∧
     carry q (10+4)=1 ∧ carry s (10+4)=1) ∧
    ((u (10+3)=12 ∧ r (10+3)=5 ∧ q (10+3)=10 ∧ s (10+3)=10 ∧
      backCarry d (W+3) (10+4)=0 ∧ backCarry u (W+3) (10+4)=1 ∧
      backCarry r (W+3) (10+4)=0 ∧
      d (10+4)=9 ∧ e (10+4)=12 ∧
      (u (10+4)=9 ∨ u (10+4)=10) ∧ r (10+4)≤2 ∧ q (10+4)≤5 ∧
      s (10+4)=q (10+4)+1) ∨
     (u (10+3)=12 ∧ r (10+3)=5 ∧ q (10+3)=11 ∧ s (10+3)=11 ∧
      backCarry d (W+3) (10+4)=0 ∧ backCarry u (W+3) (10+4)=1 ∧
      backCarry r (W+3) (10+4)=1 ∧
      ((d (10+4)=7 ∧ e (10+4)=10) ∨ (d (10+4)=8 ∧ e (10+4)=11))) ∨
     (u (10+3)=13 ∧ r (10+3)=7 ∧ q (10+3)=14 ∧ s (10+3)=14 ∧
      backCarry d (W+3) (10+4)=1 ∧ backCarry u (W+3) (10+4)=1 ∧
      backCarry r (W+3) (10+4)=0 ∧
      ((d (10+4)=14 ∧ e (10+4)=8) ∨
       ((d (10+4)=15 ∨ d (10+4)=16) ∧ e (10+4)=9)) ∧
      9≤u (10+4) ∧ u (10+4)≤14 ∧ r (10+4)≤9 ∧
      4≤s (10+4) ∧ s (10+4)≤14) ∨
     (u (10+3)=13 ∧ r (10+3)=7 ∧ q (10+3)=15 ∧ s (10+3)=15 ∧
      backCarry d (W+3) (10+4)=1 ∧ backCarry u (W+3) (10+4)=1 ∧
      backCarry r (W+3) (10+4)=1 ∧
      d (10+4)=16 ∧ e (10+4)=9 ∧ u (10+4)=14 ∧
      (r (10+4)=9 ∨ r (10+4)=10) ∧
      (q (10+4)=0 ∨ q (10+4)=1 ∨ q (10+4)=8 ∨ q (10+4)=9) ∧
      (s (10+4)=5 ∨ s (10+4)=6 ∨ s (10+4)=7 ∨ s (10+4)=14))) ∧
    s (10+4)+10*(carry q (10+5)+1)=
      q (10+4)+q (10+3)+1+backCarry q (W+3) (10+4)) ∧
    (d (10+4)=16 → backCarry d (W+3) (10+5)=0) ∧
    u (10+4)≤13 ∧ r (10+4)≤8 ∧ q (10+4)≤17 ∧ s (10+4)≤13) ∧
    (s 14=4 ∨ s 14=5 ∨ s 14=6 ∨ s 14=9 ∨ s 14=10 ∨ s 14=11)) ∧
    q 14≠9 ∧
    (s 14=5 ∨ s 14=6 ∨ s 14=9 ∨ s 14=10 ∨ s 14=11) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  dsimp only
  intro hQEleven hDSixteen hQFourteen
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualBSixteenFourteenNoFour.actual_high_seventeen_zero_b_sixteen_fourteen_no_four
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
    hQEleven hDSixteen hQFourteen

#print axioms audit_actual_high_seventeen_zero_b_sixteen_fourteen_no_four

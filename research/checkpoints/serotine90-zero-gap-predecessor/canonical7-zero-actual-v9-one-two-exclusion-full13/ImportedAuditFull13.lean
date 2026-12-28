import P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineOneTwoExclusion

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
    v 11=9 → q 14=9 → s 14=1 → s 15≠2 := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineOneTwoExclusion.actual_high_seventeen_zero_a9_v_nine_one_two_exclusion
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineOneTwoExclusion.actual_high_seventeen_zero_a9_v_nine_one_two_exclusion

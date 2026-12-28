import P196.Direct196Nongrowth.HighSeventeenZeroActualF9Refinement

set_option autoImplicit false
set_option Elab.async false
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
    (carry s 12=1 ∧
    d 12=9 ∧ carry v 11=1 ∧
    (2*(carry s 11+backCarry s (N+1) 12)+
      (carry v 11+backCarry v (N+1) 12)≤5) ∧
    a 13=d 13 ∧
    ((ff 12=9 ∧ backCarry ff W 12=0 ∧ carry ff 13=0 ∧
      13<W ∧ a 13=ff 13+9) ∨
     (ff 12=18 ∧ backCarry ff W 12=1 ∧ carry ff 13=1)) ∧
    ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧
      q 12=17 ∧ s 12=9 ∧ (v 11=0 ∨ v 11=9) ∧
      backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
      (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
      (ff 12=9 → ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5))) ∨
     (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧
      q 12=18 ∧ s 12=11 ∧ v 11=2 ∧
      backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
      (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
      (ff 12=9 → ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8))))) ∧
    (ff 12=9 → 14<W) ∧
    (v 11=9 →
      (d 13=12 ∨ d 13=13) ∧
      (ff 12=9 → ff 13=3 ∨ ff 13=4)) ∧
    (q 11=11 →
      (d 13=15 ∨ d 13=16 ∨ d 13=17) ∧
      (ff 12=9 → ff 13=6 ∨ ff 13=7 ∨ ff 13=8)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualF9Refinement.actual_high_seventeen_zero_f9_refinement
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualF9Refinement.actual_high_seventeen_zero_f9_refinement

import P196.Direct196Nongrowth.HighSeventeenZeroActualA9ZeroVCorrelated
import P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineCorrelated
import P196.Direct196Nongrowth.HighSeventeenZeroActualBGuardedCorrelation
import P196.Direct196Nongrowth.HighSeventeenZeroActualEighteenWidth

/-!
SOURCE_ONLY_UNCOMPILED.
The literal original13 inputs yield one exhaustive actual-orbit classification.
The complete actualF9 result, complete F18 width result, legacy V0 ports,
V0 correlated core, whole V9 profile, and whole B profile are retained.
The A9/B split and V0/V9 split are projections of the existing actualjoint
conclusion. No new hypothesis, arithmetic helper, search, or solver occurs.
This source construction has no Lean/native verification claim.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualBranchClassification

theorem actual_high_seventeen_zero_branch_classification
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
    ((carry s 12=1 ∧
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
      (ff 12=9 → ff 13=6 ∨ ff 13=7 ∨ ff 13=8))) ∧
    (21≤W ∧
    (ff 12=18 →
      27≤W ∧ 13<W ∧ a 13=d 13 ∧
      backCarry ff W 12=1 ∧ carry ff 13=1 ∧
      ((ff 13≤8 ∧ d 13=ff 13+9 ∧ backCarry ff W 13=0 ∧ carry ff 14=0) ∨
       (9≤ff 13 ∧ d 13=ff 13 ∧ backCarry ff W 13=1 ∧ carry ff 14=1)) ∧
      ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧ q 12=17 ∧ s 12=9 ∧
        (v 11=0 ∨ v 11=9) ∧ backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
        (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
        ((ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5)) ∨
         (ff 13=9 ∨ (12≤ff 13 ∧ ff 13≤14)))) ∨
       (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧ q 12=18 ∧ s 12=11 ∧
        v 11=2 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
        (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
        ((ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8)) ∨
         (ff 13=9 ∨ (14≤ff 13 ∧ ff 13≤17))))))) ∧
    ((v 11=0 ∧
      ((s 11=9 ∧ s 12=9 ∧
    carry s 12=1 ∧ carry s 13=1 ∧
    backCarry s (N+1) 11=1 ∧ backCarry s (N+1) 12=1 ∧
    backCarry s (N+1) 13=1 ∧ v 12=0 ∧
    carry v 12=0 ∧ carry v 13=0 ∧
    backCarry v (N+1) 11=0 ∧ backCarry v (N+1) 12=0 ∧
    (2*(carry s 11+backCarry s (N+1) 12)+
      (carry v 11+backCarry v (N+1) 12)=5) ∧
    9≤s 13) ∧
      (carry s 14=1 ∧
    v 13+19=2*s 13+backCarry s (N+1) 14 ∧
    ((s 13=9 ∧ v 13=0 ∧ backCarry s (N+1) 14=1 ∧
      carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     ((s 13=10 ∨ s 13=11) ∧ 1≤v 13 ∧ v 13≤4 ∧
      carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     (s 13=14 ∧ (v 13=9 ∨ v 13=10) ∧
      carry v 14=backCarry s (N+1) 14 ∧
      backCarry v (N+1) 13=1 ∧
      (backCarry s (N+1) 14=0 → backCarry v (N+1) 14=1)) ∨
     ((s 13=15 ∨ s 13=16) ∧ 11≤v 13 ∧ v 13≤14 ∧
      carry v 14=1 ∧ backCarry v (N+1) 13=1)))) ∧
      (carry u 14=0 ∧ carry r 13=1 ∧ carry r 14=1 ∧
    r 13=2*u 13+backCarry u N 14 ∧
    q 13+19=2*r 13+backCarry r N 14 ∧
    (((d 13)=9 ∧ (backCarry d N 14)=1 ∧ (u 13)=9 ∧ (r 13)=18 ∧ (q 13)=17 ∧ (s 13)=16) ∨
    ((d 13)=12 ∧ (backCarry d N 14)=1 ∧ (u 13)=5 ∧
      (((r 13)=10 ∧ ((q 13)=1 ∨ (q 13)=2) ∧ (s 13)=(q 13)+8) ∨
       ((r 13)=11 ∧ (q 13)=3 ∧ (s 13)=11))) ∨
    ((d 13)=13 ∧
      (((backCarry d N 14)=0 ∧ (u 13)=6 ∧
        (((r 13)=12 ∧ (q 13)=6 ∧ (s 13)=14) ∨
         ((r 13)=13 ∧ ((q 13)=7 ∨ (q 13)=8) ∧ (s 13)=(q 13)+8))) ∨
       ((backCarry d N 14)=1 ∧ (u 13)=7 ∧
        (((r 13)=14 ∧ (q 13)=10 ∧ (s 13)=9) ∨
         ((r 13)=15 ∧ ((q 13)=11 ∨ (q 13)=12) ∧ (s 13)+1=(q 13)))))) ∨
    ((d 13)=14 ∧
      (((backCarry d N 14)=0 ∧ (u 13)=8 ∧ (r 13)=17 ∧ ((q 13)=15 ∨ (q 13)=16) ∧ (s 13)+1=(q 13)) ∨
       ((backCarry d N 14)=1 ∧ (u 13)=9 ∧ (r 13)=18 ∧ (q 13)=17 ∧ (s 13)=16)))))) ∨
     (v 11=9 ∧
      (((d 13=12 ∨ d 13=13) ∧
    (ff 12=9 → ff 13=3 ∨ ff 13=4) ∧
    s 11=9 ∧ s 12=9 ∧
    carry s 12=1 ∧ carry s 13=1 ∧
    backCarry s (N+1) 11=0 ∧ backCarry s (N+1) 12=0 ∧
    backCarry s (N+1) 13=0 ∧ v 12=9 ∧
    carry v 12=1 ∧ carry v 13=1 ∧ s 13≤9 ∧
    v 13+10*carry s 14=
      2*s 13+1+backCarry s (N+1) 14 ∧
    ((s 13%5=1 ∧ backCarry s (N+1) 14=1) →
      backCarry v (N+1) 14=0) ∧
    (((s 13=0 ∨ s 13=1) ∧
      1≤v 13 ∧ v 13≤4 ∧
      carry s 14=0 ∧ carry v 14=0 ∧
      backCarry v (N+1) 13=0) ∨
     (s 13=4 ∧ (v 13=9 ∨ v 13=10) ∧
      carry s 14=0 ∧ carry v 14=1 ∧
      ((backCarry s (N+1) 14=0 ∧
        backCarry v (N+1) 13=backCarry v (N+1) 14) ∨
       (backCarry s (N+1) 14=1 ∧ backCarry v (N+1) 13=1))) ∨
     ((s 13=5 ∨ s 13=6) ∧
      11≤v 13 ∧ v 13≤14 ∧
      carry s 14=0 ∧ carry v 14=1 ∧
      backCarry v (N+1) 13=1) ∨
     (s 13=9 ∧ v 13=9 ∧
      carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧
      backCarry v (N+1) 13=backCarry v (N+1) 14))) ∧
    (s 13=9 ∧ v 13=9 ∧
    carry s 14=1 ∧ carry v 14=1 ∧
    backCarry s (N+1) 14=0 ∧
    backCarry v (N+1) 13=backCarry v (N+1) 14 ∧
    carry d 14=1 ∧ backCarry d N 14=1 ∧
    carry u 14=0 ∧ backCarry u N 14=0 ∧
    carry r 14=1 ∧
    ((d 13=12 ∧ u 13=5 ∧ r 13=10 ∧ q 13=1 ∧
      backCarry r N 14=0 ∧ carry q 14=0 ∧
      backCarry q N 13=0 ∧
      (ff 12=9 → ff 13=3)) ∨
     (d 13=13 ∧ u 13=7 ∧ r 13=14 ∧ q 13=10 ∧
      backCarry r N 14=1 ∧ carry q 14=1 ∧
      backCarry q N 13=1 ∧
      (ff 12=9 → ff 13=4)))))) ∨
     (q 11=11 ∧ v 11=2 ∧
      (a 13=d 13 ∧
    ((ff 12=9 ∧ backCarry ff W 12=0 ∧ carry ff 13=0 ∧
      13<W ∧ d 13=ff 13+9 ∧
      (ff 13=6 ∨ ff 13=7 ∨ ff 13=8) ∧
      carry ff 14=0 ∧ 14<W) ∨
     (ff 12=18 ∧ backCarry ff W 12=1 ∧ carry ff 13=1)) ∧
    (carry s 12=1 ∧ carry s 13=1 ∧
      backCarry s (N+1) 11=1 ∧ backCarry s (N+1) 12=1 ∧
      v 12=3+backCarry s (N+1) 13 ∧ 3≤v 12 ∧ v 12≤4 ∧
      carry v 12=0 ∧ carry v 13=0 ∧
      backCarry v (N+1) 11=0 ∧ backCarry v (N+1) 12=0) ∧
    (carry d 13=0 ∧ carry u 13=0 ∧ carry r 13=0 ∧ carry q 13=1 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧
      backCarry r N 13=0 ∧ backCarry q N 12=1) ∧
    ((d 13=15 ∨ d 13=16 ∨ d 13=17) ∧
      carry d 14=1 ∧ carry u 14=1 ∧ carry r 14=0 ∧
      u 13+20=2*d 13+backCarry d N 14 ∧
      r 13+20=2*u 13+backCarry u N 14 ∧
      q 13=2*r 13+backCarry r N 14 ∧
      backCarry q N 13=carry q 14 ∧
      s 13+9*carry q 14=q 13+9 ∧
      (q 13=9 → backCarry q N 14=1)) ∧
    ((d 13=15 ∧ u 13=10 ∧
      ((r 13=0 ∧ ((q 13=0 ∧ s 13=9) ∨ (q 13=1 ∧ s 13=10))) ∨
       (r 13=1 ∧ q 13=2 ∧ s 13=11))) ∨
     (d 13=15 ∧ u 13=11 ∧
      ((r 13=2 ∧ q 13=5 ∧ s 13=14) ∨
       (r 13=3 ∧ ((q 13=6 ∧ s 13=15) ∨ (q 13=7 ∧ s 13=16))))) ∨
     (d 13=16 ∧ u 13=12 ∧
      ((r 13=4 ∧ q 13=9 ∧ s 13=9) ∨
       (r 13=5 ∧ ((q 13=10 ∧ s 13=10) ∨ (q 13=11 ∧ s 13=11))))) ∨
     (d 13=16 ∧ u 13=13 ∧ r 13=7 ∧
      ((q 13=14 ∧ s 13=14) ∨ (q 13=15 ∧ s 13=15))) ∨
     (d 13=17 ∧ u 13=14 ∧ r 13=8 ∧ q 13=16 ∧ s 13=16)) ∧
    (carry s 14=1 ∧
    v 13+10*(1+backCarry s (N+1) 13)=2*s 13+1+backCarry s (N+1) 14 ∧
    ((s 13=9 ∧ backCarry s (N+1) 13=0 ∧ backCarry s (N+1) 14=0 ∧
      v 13=9 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=1 ∧
      backCarry v (N+1) 14=1) ∨
     (s 13=9 ∧ backCarry s (N+1) 13=1 ∧ backCarry s (N+1) 14=1 ∧
      v 13=0 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     ((s 13=10 ∨ s 13=11) ∧ backCarry s (N+1) 13=1 ∧
      1≤v 13 ∧ v 13≤4 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     (s 13=14 ∧ backCarry s (N+1) 13=1 ∧
      v 13=9+backCarry s (N+1) 14 ∧
      carry v 14=backCarry s (N+1) 14 ∧ backCarry v (N+1) 13=1 ∧
      (backCarry s (N+1) 14=0 → backCarry v (N+1) 14=1)) ∨
     ((s 13=15 ∨ s 13=16) ∧ backCarry s (N+1) 13=1 ∧
      11≤v 13 ∧ v 13≤14 ∧ carry v 14=1 ∧ backCarry v (N+1) 13=1)))))) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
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
  change ((carry s 12=1 ∧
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
      (ff 12=9 → ff 13=6 ∨ ff 13=7 ∨ ff 13=8))) ∧
    (21≤W ∧
    (ff 12=18 →
      27≤W ∧ 13<W ∧ a 13=d 13 ∧
      backCarry ff W 12=1 ∧ carry ff 13=1 ∧
      ((ff 13≤8 ∧ d 13=ff 13+9 ∧ backCarry ff W 13=0 ∧ carry ff 14=0) ∨
       (9≤ff 13 ∧ d 13=ff 13 ∧ backCarry ff W 13=1 ∧ carry ff 14=1)) ∧
      ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧ q 12=17 ∧ s 12=9 ∧
        (v 11=0 ∨ v 11=9) ∧ backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
        (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
        ((ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5)) ∨
         (ff 13=9 ∨ (12≤ff 13 ∧ ff 13≤14)))) ∨
       (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧ q 12=18 ∧ s 12=11 ∧
        v 11=2 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
        (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
        ((ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8)) ∨
         (ff 13=9 ∨ (14≤ff 13 ∧ ff 13≤17))))))) ∧
    ((v 11=0 ∧
      ((s 11=9 ∧ s 12=9 ∧
    carry s 12=1 ∧ carry s 13=1 ∧
    backCarry s (N+1) 11=1 ∧ backCarry s (N+1) 12=1 ∧
    backCarry s (N+1) 13=1 ∧ v 12=0 ∧
    carry v 12=0 ∧ carry v 13=0 ∧
    backCarry v (N+1) 11=0 ∧ backCarry v (N+1) 12=0 ∧
    (2*(carry s 11+backCarry s (N+1) 12)+
      (carry v 11+backCarry v (N+1) 12)=5) ∧
    9≤s 13) ∧
      (carry s 14=1 ∧
    v 13+19=2*s 13+backCarry s (N+1) 14 ∧
    ((s 13=9 ∧ v 13=0 ∧ backCarry s (N+1) 14=1 ∧
      carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     ((s 13=10 ∨ s 13=11) ∧ 1≤v 13 ∧ v 13≤4 ∧
      carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     (s 13=14 ∧ (v 13=9 ∨ v 13=10) ∧
      carry v 14=backCarry s (N+1) 14 ∧
      backCarry v (N+1) 13=1 ∧
      (backCarry s (N+1) 14=0 → backCarry v (N+1) 14=1)) ∨
     ((s 13=15 ∨ s 13=16) ∧ 11≤v 13 ∧ v 13≤14 ∧
      carry v 14=1 ∧ backCarry v (N+1) 13=1)))) ∧
      (carry u 14=0 ∧ carry r 13=1 ∧ carry r 14=1 ∧
    r 13=2*u 13+backCarry u N 14 ∧
    q 13+19=2*r 13+backCarry r N 14 ∧
    (((d 13)=9 ∧ (backCarry d N 14)=1 ∧ (u 13)=9 ∧ (r 13)=18 ∧ (q 13)=17 ∧ (s 13)=16) ∨
    ((d 13)=12 ∧ (backCarry d N 14)=1 ∧ (u 13)=5 ∧
      (((r 13)=10 ∧ ((q 13)=1 ∨ (q 13)=2) ∧ (s 13)=(q 13)+8) ∨
       ((r 13)=11 ∧ (q 13)=3 ∧ (s 13)=11))) ∨
    ((d 13)=13 ∧
      (((backCarry d N 14)=0 ∧ (u 13)=6 ∧
        (((r 13)=12 ∧ (q 13)=6 ∧ (s 13)=14) ∨
         ((r 13)=13 ∧ ((q 13)=7 ∨ (q 13)=8) ∧ (s 13)=(q 13)+8))) ∨
       ((backCarry d N 14)=1 ∧ (u 13)=7 ∧
        (((r 13)=14 ∧ (q 13)=10 ∧ (s 13)=9) ∨
         ((r 13)=15 ∧ ((q 13)=11 ∨ (q 13)=12) ∧ (s 13)+1=(q 13)))))) ∨
    ((d 13)=14 ∧
      (((backCarry d N 14)=0 ∧ (u 13)=8 ∧ (r 13)=17 ∧ ((q 13)=15 ∨ (q 13)=16) ∧ (s 13)+1=(q 13)) ∨
       ((backCarry d N 14)=1 ∧ (u 13)=9 ∧ (r 13)=18 ∧ (q 13)=17 ∧ (s 13)=16)))))) ∨
     (v 11=9 ∧
      (((d 13=12 ∨ d 13=13) ∧
    (ff 12=9 → ff 13=3 ∨ ff 13=4) ∧
    s 11=9 ∧ s 12=9 ∧
    carry s 12=1 ∧ carry s 13=1 ∧
    backCarry s (N+1) 11=0 ∧ backCarry s (N+1) 12=0 ∧
    backCarry s (N+1) 13=0 ∧ v 12=9 ∧
    carry v 12=1 ∧ carry v 13=1 ∧ s 13≤9 ∧
    v 13+10*carry s 14=
      2*s 13+1+backCarry s (N+1) 14 ∧
    ((s 13%5=1 ∧ backCarry s (N+1) 14=1) →
      backCarry v (N+1) 14=0) ∧
    (((s 13=0 ∨ s 13=1) ∧
      1≤v 13 ∧ v 13≤4 ∧
      carry s 14=0 ∧ carry v 14=0 ∧
      backCarry v (N+1) 13=0) ∨
     (s 13=4 ∧ (v 13=9 ∨ v 13=10) ∧
      carry s 14=0 ∧ carry v 14=1 ∧
      ((backCarry s (N+1) 14=0 ∧
        backCarry v (N+1) 13=backCarry v (N+1) 14) ∨
       (backCarry s (N+1) 14=1 ∧ backCarry v (N+1) 13=1))) ∨
     ((s 13=5 ∨ s 13=6) ∧
      11≤v 13 ∧ v 13≤14 ∧
      carry s 14=0 ∧ carry v 14=1 ∧
      backCarry v (N+1) 13=1) ∨
     (s 13=9 ∧ v 13=9 ∧
      carry s 14=1 ∧ carry v 14=1 ∧
      backCarry s (N+1) 14=0 ∧
      backCarry v (N+1) 13=backCarry v (N+1) 14))) ∧
    (s 13=9 ∧ v 13=9 ∧
    carry s 14=1 ∧ carry v 14=1 ∧
    backCarry s (N+1) 14=0 ∧
    backCarry v (N+1) 13=backCarry v (N+1) 14 ∧
    carry d 14=1 ∧ backCarry d N 14=1 ∧
    carry u 14=0 ∧ backCarry u N 14=0 ∧
    carry r 14=1 ∧
    ((d 13=12 ∧ u 13=5 ∧ r 13=10 ∧ q 13=1 ∧
      backCarry r N 14=0 ∧ carry q 14=0 ∧
      backCarry q N 13=0 ∧
      (ff 12=9 → ff 13=3)) ∨
     (d 13=13 ∧ u 13=7 ∧ r 13=14 ∧ q 13=10 ∧
      backCarry r N 14=1 ∧ carry q 14=1 ∧
      backCarry q N 13=1 ∧
      (ff 12=9 → ff 13=4)))))) ∨
     (q 11=11 ∧ v 11=2 ∧
      (a 13=d 13 ∧
    ((ff 12=9 ∧ backCarry ff W 12=0 ∧ carry ff 13=0 ∧
      13<W ∧ d 13=ff 13+9 ∧
      (ff 13=6 ∨ ff 13=7 ∨ ff 13=8) ∧
      carry ff 14=0 ∧ 14<W) ∨
     (ff 12=18 ∧ backCarry ff W 12=1 ∧ carry ff 13=1)) ∧
    (carry s 12=1 ∧ carry s 13=1 ∧
      backCarry s (N+1) 11=1 ∧ backCarry s (N+1) 12=1 ∧
      v 12=3+backCarry s (N+1) 13 ∧ 3≤v 12 ∧ v 12≤4 ∧
      carry v 12=0 ∧ carry v 13=0 ∧
      backCarry v (N+1) 11=0 ∧ backCarry v (N+1) 12=0) ∧
    (carry d 13=0 ∧ carry u 13=0 ∧ carry r 13=0 ∧ carry q 13=1 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧
      backCarry r N 13=0 ∧ backCarry q N 12=1) ∧
    ((d 13=15 ∨ d 13=16 ∨ d 13=17) ∧
      carry d 14=1 ∧ carry u 14=1 ∧ carry r 14=0 ∧
      u 13+20=2*d 13+backCarry d N 14 ∧
      r 13+20=2*u 13+backCarry u N 14 ∧
      q 13=2*r 13+backCarry r N 14 ∧
      backCarry q N 13=carry q 14 ∧
      s 13+9*carry q 14=q 13+9 ∧
      (q 13=9 → backCarry q N 14=1)) ∧
    ((d 13=15 ∧ u 13=10 ∧
      ((r 13=0 ∧ ((q 13=0 ∧ s 13=9) ∨ (q 13=1 ∧ s 13=10))) ∨
       (r 13=1 ∧ q 13=2 ∧ s 13=11))) ∨
     (d 13=15 ∧ u 13=11 ∧
      ((r 13=2 ∧ q 13=5 ∧ s 13=14) ∨
       (r 13=3 ∧ ((q 13=6 ∧ s 13=15) ∨ (q 13=7 ∧ s 13=16))))) ∨
     (d 13=16 ∧ u 13=12 ∧
      ((r 13=4 ∧ q 13=9 ∧ s 13=9) ∨
       (r 13=5 ∧ ((q 13=10 ∧ s 13=10) ∨ (q 13=11 ∧ s 13=11))))) ∨
     (d 13=16 ∧ u 13=13 ∧ r 13=7 ∧
      ((q 13=14 ∧ s 13=14) ∨ (q 13=15 ∧ s 13=15))) ∨
     (d 13=17 ∧ u 13=14 ∧ r 13=8 ∧ q 13=16 ∧ s 13=16)) ∧
    (carry s 14=1 ∧
    v 13+10*(1+backCarry s (N+1) 13)=2*s 13+1+backCarry s (N+1) 14 ∧
    ((s 13=9 ∧ backCarry s (N+1) 13=0 ∧ backCarry s (N+1) 14=0 ∧
      v 13=9 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=1 ∧
      backCarry v (N+1) 14=1) ∨
     (s 13=9 ∧ backCarry s (N+1) 13=1 ∧ backCarry s (N+1) 14=1 ∧
      v 13=0 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     ((s 13=10 ∨ s 13=11) ∧ backCarry s (N+1) 13=1 ∧
      1≤v 13 ∧ v 13≤4 ∧ carry v 14=0 ∧ backCarry v (N+1) 13=0) ∨
     (s 13=14 ∧ backCarry s (N+1) 13=1 ∧
      v 13=9+backCarry s (N+1) 14 ∧
      carry v 14=backCarry s (N+1) 14 ∧ backCarry v (N+1) 13=1 ∧
      (backCarry s (N+1) 14=0 → backCarry v (N+1) 14=1)) ∨
     ((s 13=15 ∨ s 13=16) ∧ backCarry s (N+1) 13=1 ∧
      11≤v 13 ∧ v 13≤14 ∧ carry v 14=1 ∧ backCarry v (N+1) 13=1))))))
  have hZeroProfile :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualA9ZeroVCorrelated.actual_high_seventeen_zero_a9_zero_v_correlated
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hNineProfile :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineCorrelated.actual_high_seventeen_zero_a9_v_nine_correlated
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hBProfile :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualBGuardedCorrelation.actual_high_seventeen_zero_b_guarded_correlation
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hWidth :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualEighteenWidth.actual_high_seventeen_zero_eighteen_width_and_successor
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  refine ⟨hNineProfile.1, hWidth, ?_⟩
  rcases hNineProfile.1.1.2.2.2.2.2.2 with hA9 | hB
  · rcases hA9.2.2.2.2.2.2.1 with hZero | hNine
    · exact Or.inl ⟨hZero, hZeroProfile.1.2 hZero, hZeroProfile.2 hZero⟩
    · exact Or.inr (Or.inl ⟨hNine, hNineProfile.2 hNine⟩)
  · exact Or.inr (Or.inr
      ⟨hB.2.1, hB.2.2.2.2.2.2.1, hBProfile.2 hB.2.1⟩)

#print axioms actual_high_seventeen_zero_branch_classification
end P196.Direct196Nongrowth.HighSeventeenZeroActualBranchClassification

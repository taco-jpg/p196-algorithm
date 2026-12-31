import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceEighteenOneGrowingContinuation

/-!
Actual small-third obstruction used by the retained six-thirteen growing arm.
Every backward step is the canonical predecessor of the supplied actual word.
The final head-one obstruction is an existing accepted result; it is reused
without copying its proof. No inverse enumeration or numerical orbit is run.
-/
namespace Actual196EightThreeSmallThirdObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem small_second_nongrowing
    (u v w x : Nat) (hu : 1≤u) (hU : u≤9) (hsmall : v+1<u)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix (nextColumns q K) 4=[u,v,w,x]) :
    DecimalDigits.carry q K=0 := by
  have hdead : ∀ s, OverflowTail [v,w,x] s (u+9) 1 1 → False := by
    intro s ht
    obtain ⟨a,z,_rest,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons ht
    have hb := growing_output_bounds u 1 v a z (by decide) hz
      (by simpa only [Nat.mul_one] using hy)
      (by simpa only [Nat.mul_one] using he)
    omega
  exact short_forward_nongrowing u [v,w,x] hu hU hdead
    q K ha (by change 4≤K; exact hK) hp

private theorem small_third_source_bound
    (v a z : Nat) (hv : v≤8) (hz : z<2)
    (hy : SevenColumn.carry a z=1)
    (he : v=lowDigit a 0+lowDigit a z) :
    10≤a ∧ a≤14 := by
  unfold SevenColumn.carry at hy
  unfold SevenColumn.lowDigit at he
  omega

private theorem zero_source_zero
    (a z : Nat) (hz : z<2)
    (hy : SevenColumn.carry a z=0)
    (he : 0=lowDigit a 0+lowDigit a z) :
    a=0 ∧ z=0 := by
  unfold SevenColumn.carry at hy
  unfold SevenColumn.lowDigit at he
  omega

private theorem eight_three_small_source
    (v w : Nat) (hv : v≤8) (s : List Nat)
    (h : NoOverflow [8,3,v,w] s 0 0) :
    ∃ c d, 10≤c ∧ c≤14 ∧ s=[4,1,c,d] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,_hC,_hD,hp,hq,hr,_hz,
    hy0,hv0,hy1,hv1,hy2,hv2,_hy3,_hv3⟩ :=
    nongrowing_four_view 8 3 v w s h
  have hfirst := nongrowing_inverse_unique 8 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA4 : A=4 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceDiv] using hfirst.1
  have hp0 : p=0 := by
    simpa only [Nat.sub_zero,Nat.reduceMod] using hfirst.2.1
  have hsecond := nongrowing_inverse_unique 3 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq
    (by simpa only [hp0] using hy1)
    (by simpa only [hfirst.2.2] using hv1)
  have hB1 : B=1 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceDiv] using hsecond.1
  have hq1 : q=1 := by
    simpa only [Nat.sub_zero,Nat.reduceMod] using hsecond.2.1
  have hC := small_third_source_bound v C r hv hr
    (by simpa only [hq1] using hy2)
    (by simpa only [hfirst.2.2,hsecond.2.2] using hv2)
  refine ⟨C,D,hC.1,hC.2,?_⟩
  simpa only [hA4,hB1] using hs

private theorem four_one_middle_source
    (v w : Nat) (hlo : 10≤v) (hhi : v≤14) (s : List Nat)
    (h : NoOverflow [4,1,v,w] s 0 0) :
    ∃ c d, 15≤c ∧ c≤17 ∧ s=[2,0,c,d] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,_hD,hp,hq,hr,_hz,
    hy0,hv0,hy1,hv1,hy2,hv2,_hy3,_hv3⟩ :=
    nongrowing_four_view 4 1 v w s h
  have hfirst := nongrowing_inverse_unique 4 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA2 : A=2 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceDiv] using hfirst.1
  have hp0 : p=0 := by
    simpa only [Nat.sub_zero,Nat.reduceMod] using hfirst.2.1
  have hsecond := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq
    (by simpa only [hp0] using hy1)
    (by simpa only [hfirst.2.2] using hv1)
  have hB0 : B=0 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceDiv] using hsecond.1
  have hq1 : q=1 := by
    simpa only [Nat.sub_zero,Nat.reduceMod] using hsecond.2.1
  have hthird := nongrowing_inverse_unique v C 0 1 r
    (by omega) (by omega) (by omega) hC (by decide) hr
    (by simpa only [hq1] using hy2)
    (by simpa only [hfirst.2.2,hsecond.2.2] using hv2)
  have hCeq : C=10+v/2 := by
    simpa only [Nat.mul_one,Nat.sub_zero] using hthird.1
  refine ⟨C,D,by omega,by omega,?_⟩
  simpa only [hA2,hB0] using hs

private theorem two_zero_large_source
    (v w : Nat) (hlo : 15≤v) (hhi : v≤17) (s : List Nat)
    (h : NoOverflow [2,0,v,w] s 0 0) :
    ∃ c d, c≤8 ∧ s=[1,0,c,d] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,_hB,hC,_hD,hp,hq,hr,_hz,
    hy0,hv0,hy1,hv1,hy2,hv2,_hy3,_hv3⟩ :=
    nongrowing_four_view 2 0 v w s h
  have hfirst := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA1 : A=1 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceDiv] using hfirst.1
  have hp0 : p=0 := by
    simpa only [Nat.sub_zero,Nat.reduceMod] using hfirst.2.1
  have hsecond := zero_source_zero B q hq
    (by simpa only [hp0] using hy1)
    (by simpa only [hfirst.2.2] using hv1)
  have hBlow : SevenColumn.carry B 0=0 := by
    rw [hsecond.1]
    all_goals rfl
  have hthird := nongrowing_inverse_unique v C 0 0 r
    (by omega) hhi (by omega) hC (by decide) hr
    (by simpa only [hsecond.2] using hy2)
    (by simpa only [hfirst.2.2,hBlow] using hv2)
  have hCeq : C=v/2 := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using hthird.1
  refine ⟨C,D,by omega,?_⟩
  simpa only [hA1,hsecond.1] using hs

/-- The three predecessors are the SAME actual words used by the final accepted guard. -/
theorem actual_eight_three_small_third_impossible
    (t L v w : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,3,v,w]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_maps,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 3 v w d hL hd hp
      (small_second_nongrowing 8 3 v w (by decide) (by decide) (by decide))
  obtain ⟨c,x,hclo,hchi,hprefix⟩ :=
    eight_three_small_source v w hv _ hno
  obtain ⟨f,H,hf,hHK,_hw2,_maps2,_ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 4 1 c x e
      (by omega) he hprefix
      (small_second_nongrowing 4 1 c x (by decide) (by decide) (by decide))
  obtain ⟨u,y,hulo,huhi,hprefix2⟩ :=
    four_one_middle_source c x hclo hchi _ hno2
  obtain ⟨g,J,hg,hJH,_hw3,_maps3,_ho3,hno3⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) H 2 0 u y f
      (by omega) hf hprefix2
      (small_second_nongrowing 2 0 u y (by decide) (by decide) (by decide))
  obtain ⟨a,b,ha,hprefix3⟩ :=
    two_zero_large_source u y hulo huhi _ hno3
  exact Actual196FourteenSourceEighteenOneGrowingContinuation.actual_one_zero_small_impossible
    (((t-1)-1)-1) J a b g (by omega) ha hg hprefix3

end Actual196EightThreeSmallThirdObstruction

#print axioms Actual196EightThreeSmallThirdObstruction.actual_eight_three_small_third_impossible

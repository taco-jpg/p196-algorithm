import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Three actual-prefix obstructions used in the remaining six-thirteen ancestor arm.
All earlier rows are the SAME canonical predecessors supplied by the accepted
actual-map API. The accepted actual one-large obstruction is reused directly.
The surviving [6,13,9,7] arm and the full selected first-hit branch remain open.
No inverse table, numerical search, or native result is claimed here.
-/
namespace Actual196SixThirteenFourSevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_six_nongrowing_one_thirteen
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [3,6,v,w] s 0 0) :
    ∃ rest, s = 1 :: 13 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 3 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha01 : a0=1 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,_hport1,_hlow1⟩ :=
    nongrowing_inverse_unique 6 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha113 : a1=13 := by simpa using hsecond
  exact ⟨s2,by rw [hs0,hs1,ha01,ha113]⟩

private theorem three_six_large_growing_false
    (v w : Nat) (hv : 14≤v) (s : List Nat)
    (h : OverflowTail [6,v,w] s 12 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨haeq,halow⟩ := growing_source_balance 3 3 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  have hbound := growing_output_bounds 3 p v b q hp hq hy1 he1
  omega

theorem actual_three_six_large_impossible
    (t L v w : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hv : 14≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,6,v,w]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [6,v,w] (by decide) (by decide)
      (three_six_large_growing_false v w hv)
      q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 6 v w d hL hd hp hmode
  obtain ⟨_rest,hs⟩ := three_six_nongrowing_one_thirteen v w _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 13 at h1
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e htime (by omega) he h0 (by omega)

private theorem three_six_twelve_delayed_lower
    (p b q r : Nat)
    (hp : p<2) (hq : q<2) (hr : r<2)
    (he : 12=SevenColumn.lowDigit b p+SevenColumn.lowDigit (3+9*p) q)
    (hreverse : SevenColumn.carry b r=q) :
    8≤SevenColumn.lowDigit b r := by
  have hp01 : p=0 ∨ p=1 := by omega
  have hq01 : q=0 ∨ q=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hp01 with rfl | rfl <;>
    rcases hq01 with rfl | rfl <;>
    rcases hr01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    omega

private theorem three_six_twelve_three_growing_false
    (s : List Nat) (h : OverflowTail [6,12,3] s 12 1 1) : False := by
  obtain ⟨a,b,c,p,q,r,_n,_hs,ha,_hb,_hc,hp,hq,hr,_hn,
    hy0,he0,hy1,he1,hy2,he2,_hy3⟩ :=
    overflow_three_view 6 12 3 12 s h
  obtain ⟨haeq,halow⟩ := growing_source_balance 3 3 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  have hbound := three_six_twelve_delayed_lower p b q r hp hq hr he1 hy2
  omega

theorem actual_three_six_twelve_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,6,12,3]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [6,12,3] (by decide) (by decide)
      three_six_twelve_three_growing_false
      q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 6 12 3 d hL hd hp hmode
  obtain ⟨_rest,hs⟩ := three_six_nongrowing_one_thirteen 12 3 _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 13 at h1
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e htime (by omega) he h0 (by omega)

private theorem six_thirteen_four_seven_growing_false
    (s : List Nat) (h : OverflowTail [13,4,7] s 15 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨haeq,halow⟩ := growing_source_balance 6 7 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  have hbound := growing_output_bounds 7 p 4 b q hp hq hy1 he1
  omega

private theorem six_thirteen_four_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,13,4,7] s 0 0) :
    ∃ rest, s = 3 :: 6 :: 12 :: 3 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 6 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha03 : a0=3 := by simpa using hfirst
  have hz00 : z0=0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 13 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha16 : a1=6 := by simpa using hsecond
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 4 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha212 : a2=12 := by simpa using hthird
  have hz20 : z2=0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique 7 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha33 : a3=3 := by simpa using hfourth
  exact ⟨s4,by rw [hs0,hs1,hs2,hs3,ha03,ha16,ha212,ha33]⟩

theorem actual_six_thirteen_four_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,13,4,7]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [13,4,7] (by decide) (by decide)
      six_thirteen_four_seven_growing_false
      q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 13 4 7 d hL hd hp hmode
  obtain ⟨_rest,hs⟩ := six_thirteen_four_seven_nongrowing_source _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 6 at h1
  change columnSum e K 2 = 12 at h2
  change columnSum e K 3 = 3 at h3
  have hprefix : wordPrefix (columnSum e K) 4 = [3,6,12,3] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact actual_three_six_twelve_three_impossible (t-1) K e (by omega) he hprefix

#print axioms actual_three_six_large_impossible
#print axioms actual_three_six_twelve_three_impossible
#print axioms actual_six_thirteen_four_seven_impossible
end Actual196SixThirteenFourSevenObstruction

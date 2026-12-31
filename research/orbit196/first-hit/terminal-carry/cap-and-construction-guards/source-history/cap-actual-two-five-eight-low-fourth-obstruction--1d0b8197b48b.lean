import P196.Actual196OneGrowthFirstHitSeventeenLowFixedObstructions

/-!
An actual [2,5,8,v] prefix has fourth entry at least4 when its width is at least5.
The same growing-output bound and three nongrowing predecessor columns used in
source b3b20's fourth2 obstruction are generalized to v<=3. The inherited proof
layout and existing fourth2 instance carry zero new mathematical credit.
The nongrowing arm reaches the SAME canonical [1,2,14] predecessor.
This prerequisite does not exclude the separate [13,6,9,17] growing ancestor,
the complete low-one branch, or any original first-hit entrance.
-/
namespace CapActualTwoFiveEightLowFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196OneGrowthFirstHitSeventeenLowFixedObstructions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_five_eight_low_growing_false
    (v : Nat) (hv : v≤3) (s : List Nat) (h : OverflowTail [5,8,v] s 11 1 1) : False := by
  obtain ⟨a,b,c,p,q,r,_n,_hs,ha,hb,_hc,hp,hq,hr,_hn,
    hy0,he0,hy1,he1,hy2,he2,_hy3⟩ :=
    overflow_three_view 5 8 v 11 s h
  obtain ⟨haeq,halow⟩ := growing_source_balance 2 3 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance 3 5 p b q r
    (by decide) (by decide) hp hb hq hr hy1 he1 hy2
  rw [halow,hblow,hbeq] at he2
  rw [hbeq] at hy2
  have hbound := growing_output_bounds 5 q v c r hq hr hy2 he2
  omega

private theorem two_five_eight_nongrowing_source
    (v : Nat) (s : List Nat) (h : NoOverflow [2,5,8,v] s 0 0) :
    ∃ rest, s = 1 :: 2 :: 14 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 2 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha01 : a0 = 1 := by simpa using hfirst
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 5 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha12 : a1 = 2 := by simpa using hsecond
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,_hport2,_hlow2⟩ :=
    nongrowing_inverse_unique 8 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha214 : a2 = 14 := by simpa using hthird
  exact ⟨s3,by rw [hs0,hs1,hs2,ha01,ha12,ha214]⟩

theorem actual_two_five_eight_low_fourth_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,5,8,v]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 2 [5,8,v] (by decide) (by decide)
      (two_five_eight_low_growing_false v hv) q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 5 8 v d hL hd hp hmode
  obtain ⟨_rest,hs⟩ := two_five_eight_nongrowing_source v _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 2 at h1
  change columnSum e K 2 = 14 at h2
  have hsource : wordPrefix (columnSum e K) 3 = [1,2,14] := by
    rw [prefix_three,h0,h1,h2]
  exact actual_one_two_large_impossible (t-1) K 14 e (by omega)
    (by decide) he hsource

#print axioms actual_two_five_eight_low_fourth_impossible

end CapActualTwoFiveEightLowFourthObstruction

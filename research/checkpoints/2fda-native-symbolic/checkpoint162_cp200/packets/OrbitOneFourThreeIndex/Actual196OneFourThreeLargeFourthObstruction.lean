import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The actual prefix [1,4,3,F] cannot have F at least eleven.
Its growing first-four source has the exact initial coefficients
10,3+9*a,9*b. The existing base-zero output bound then gives F<=10.
Both source-zero and source-nine alternatives are retained.
-/
namespace Actual196OneFourThreeLargeFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem one_four_three_large_growing_false
    (F : Nat) (s : List Nat) (hF : 11≤F)
    (h : OverflowTail [4,3,F] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨r,hr,hreverse0⟩ := tail0.outer_carry
  have hfirst := growing_source_balance 1 3 1 a p r
    (by decide) (by decide) (by decide) ha hp hr hy0 hv0 hreverse0
  rw [hfirst.2,hfirst.1] at tail0
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  have hsecond := growing_equal_balance 3 p b q r1
    hp hb hq hr1 hy1 hv1 hreverse1
  rw [hsecond.2.1,hsecond.1] at tail1
  obtain ⟨c,z,_s3,_hs2,_hc,hz,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  have hbound := growing_output_bounds 0 q F c z hq hz
    (by simpa only [Nat.zero_add] using hy2)
    (by simpa only [Nat.zero_add] using hv2)
  omega

theorem actual_one_four_three_large_fourth_impossible
    (t L F : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hF : 11≤F)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,3,F]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hmode⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  have hKL : K+1=L := by
    unfold nextWidth at hwidth
    rw [if_neg (by omega)] at hwidth
    exact hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,4,3,F] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=
          wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,
          nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,
          nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),
          hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,4,3,F] := hp
  have hframe := growing_prefix_frame 1 [4,3,F] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hmode hip
  exact one_four_three_large_growing_false F _ hF hframe.2

#print axioms actual_one_four_three_large_fourth_impossible

end Actual196OneFourThreeLargeFourthObstruction

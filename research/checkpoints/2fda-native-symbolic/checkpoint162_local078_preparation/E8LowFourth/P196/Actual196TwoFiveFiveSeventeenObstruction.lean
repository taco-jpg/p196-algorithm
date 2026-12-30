import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196OneGrowthFirstHitSeventeenLowFixedObstructions

/-!
A six-column actual obstruction used by the SAME E8 incoming history.
The growing mode has sixth output at most14. The nongrowing mode keeps the
same earlier canonical witness and invokes the accepted [1,2,v>=12]
obstruction. Existing mode, frame and head-one support has zero helper credit.
-/
namespace Actual196TwoFiveFiveSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_five_five_seventeen_growing_false
    (s : List Nat) (h : OverflowTail [5,5,3,5,17] s 11 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨u0,hu0,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 2 3 1 a p u0
    (by decide) (by decide) (by decide) ha hp hu0 hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hr1⟩ := tail1.outer_carry
  obtain ⟨hbEq,hbLow⟩ := growing_source_balance 3 2 p b q u1
    (by decide) (by decide) hp hb hq hu1 hy1 he1 hr1
  rw [hbLow,hbEq] at tail1
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hr2⟩ := tail2.outer_carry
  obtain ⟨hcEq,hcLow⟩ := growing_source_balance 2 1 q c r u2
    (by decide) (by decide) hq hc hr hu2 hy2 he2 hr2
  rw [hcLow,hcEq] at tail2
  obtain ⟨d,z,_s4,_hs3,hd,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hr3⟩ := tail3.outer_carry
  obtain ⟨hdEq,hdLow⟩ := growing_source_balance 1 4 r d z u3
    (by decide) (by decide) hr hd hz hu3 hy3 he3 hr3
  rw [hdLow,hdEq] at tail3
  obtain ⟨e,n,_s5,_hs4,_he,hn,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have hbound := growing_output_bounds 4 z 17 e n hz hn hy4 he4
  omega

private theorem two_five_five_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,5,5] s 0 0) :
    s = [1,2,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=2 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=12 ∧ z2=1 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2.1]

theorem actual_two_five_five_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [2,5,5,3,5,17]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : L ≤ K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip : wordPrefix (nextColumns q K) 6 = [2,5,5,3,5,17] := by
    have heq : wordPrefix (nextColumns q K) 6 = wordPrefix (columnSum d L) 6 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3,nextColumns q K 4,nextColumns q K 5] =
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,
          columnSum d L 3,columnSum d L 4,columnSum d L 5]
      rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
        hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
    exact heq.trans hp
  have hn := short_forward_nongrowing 2 [5,5,3,5,17] (by decide) (by decide)
    two_five_five_seventeen_growing_false q K ha (by change 6 ≤ K; omega) hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hip
  change nextColumns q K 0=2 at h0
  change nextColumns q K 1=5 at h1
  change nextColumns q K 2=5 at h2
  have hip3 : wordPrefix (nextColumns q K) 3 = [2,5,5] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2] = [2,5,5]
    rw [h0,h1,h2]
  have hno := nongrowing_prefix q K 3 [2,5,5] ha (by omega) hn hip3
  have hs := two_five_five_nongrowing_source _ hno
  exact Actual196OneGrowthFirstHitSeventeenLowFixedObstructions.actual_one_two_large_impossible
    (t-1) K 12 e (by omega) (by decide) he hs

#print axioms actual_two_five_five_seventeen_impossible

end Actual196TwoFiveFiveSeventeenObstruction

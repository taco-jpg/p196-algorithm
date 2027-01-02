import Lean
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFourNineFifteenActual

/-!
Continue the actual [2,7,7,9] branch isolated by the exceptional-nine
source-only CP367. Reuse the admitted forced-growing [2,7,7] mode and
growing_source_balance. All three reverse bits remain correlated with
the actual predecessor. The structural four-column extraction is the
four-column specialization of fixed_growing_five_frame (276834b).
Source only: original strict, default checker and full applied audit pending.
-/
namespace Actual196TwoSevenSevenNineGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196TwoFourteenPZeroAOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twoSevenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.Name.num
    (`_private ++ `P196.Actual196TwoFourteenPZeroAOneNineNineEleven) 0 ++
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem growing_tail_nine_sources
    (s : List Nat) (h : OverflowTail [7,7,9] s 11 1 1) :
    ∃ z w r, z<2 ∧ w<2 ∧ r<2 ∧
      s=[5+9*z,2+9*w,7+9*r] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,hs3,hc,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u,hu,hy4⟩ := tail3.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2 hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 2 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  obtain ⟨heq3,_hlow3⟩ := growing_source_balance 2 7 w c r u
    (by decide) (by decide) hw hc hr hu hy3 hv3 hy4
  cases tail3
  exact ⟨z,w,r,hz,hw,hr,by rw [hs1,hs2,hs3,heq1,heq2,heq3]⟩

theorem actual_two_seven_seven_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,7,7,9]) :
    ∃ e K z w r, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ z<2 ∧ w<2 ∧ r<2 ∧
      wordPrefix (columnSum e K) 4=[11,5+9*z,2+9*w,7+9*r] ∧
      OverflowTail [7,7,9] (segment (columnSum e K) 1 3) 11 1 1 := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3=[2,7,7] at hp3
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    (twoSevenPrior% actual_two_seven_seven_growing_predecessor)
      t L d (by omega) (by omega) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0=2 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0=1+lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : 2=1+lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0<19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨v,hv,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hv hy houter
  have hzero : q 0=11 := by simpa [overflowFirst] using heq.symm
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 3=[7,7,9] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [7,7,9] (segment q 1 3) 11 1 1 at htail
  obtain ⟨z,w,r,hz,hwb,hr,hseg⟩ := growing_tail_nine_sources _ htail
  have hprefix : wordPrefix q 4=[11,5+9*z,2+9*w,7+9*r] := by
    have hh := congrArg (fun s : List Nat => 11 :: s) hseg
    change [11,q 1,q 2,q 3]=[11,5+9*z,2+9*w,7+9*r] at hh
    rw [prefix_four,hzero]
    exact hh
  exact ⟨e,K,z,w,r,he,hKL,hw,hcols,ho,hz,hwb,hr,hprefix,htail⟩

end Actual196TwoSevenSevenNineGrowingHistory
#print axioms Actual196TwoSevenSevenNineGrowingHistory.actual_two_seven_seven_nine_growing_history

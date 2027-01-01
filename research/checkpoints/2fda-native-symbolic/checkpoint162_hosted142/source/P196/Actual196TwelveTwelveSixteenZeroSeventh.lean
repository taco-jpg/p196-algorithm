import Lean
import P196.Actual196SixThirteenNineSevenSelectedSeventh

/-!
Selected actual zero-tail obstruction arising in the retained first-family route.
The existing actual six-six mode theorem and carry balances are reused.
This proof does not close the entire [6,13,9,7,1,9,13+n] family.
-/
namespace Actual196TwelveTwelveSixteenZeroSeventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "zeroSeventhAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "zeroSeventhImage%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

private theorem twelve_zero_tail_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [12,12,6,16,12,6,0] s 0 0) :
    s=[6,6,3,8,6,3,0] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=3 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 6 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=8 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 16 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=6 ∧ z4=0 ∧ SevenColumn.carry A4 0=0 := by
    simpa using nongrowing_inverse_unique 12 A4 0 0 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 : A5=3 ∧ z5=0 ∧ SevenColumn.carry A5 0=0 := by
    simpa using nongrowing_inverse_unique 6 A5 0 0 z5
      (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
  rw [h5.2.2,h5.2.1] at tail5
  obtain ⟨A6,z6,_s7,hs6,_hA6,_hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
  have h6 := (zeroSeventhAccepted% nongrowing_zero_zero) A6 z6 hy6 he6
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6.1]

private theorem six_six_zero_seventh_growing_impossible
    (s : List Nat)
    (h : OverflowTail [6,3,8,6,3,0] s 15 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨F,v,s2,_hs1,hF,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hshift : SevenColumn.lowDigit 15 u=SevenColumn.lowDigit 12 u+3 := by
    have hu01 : u=0 ∨ u=1 := by omega
    rcases hu01 with rfl|rfl <;> decide +kernel
  have hthree : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u := by
    rw [hshift] at he0
    omega
  have hfirst := (zeroSeventhAccepted% three_after_twelve_source)
    A u v hA hu hv hy1 hthree
  rw [hfirst.2.1,hfirst.1] at he1
  rw [hfirst.2.1] at tail1
  obtain ⟨G,w,s3,_hs2,hG,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := (zeroSeventhAccepted% three_seven_after_zero_nine_source)
    0 F u v w (by decide) hF hu hv hw hfirst.2.2 hy2 he1
  have hFshape : F=3+9*v := by simpa using hsecond.1
  rw [hsecond.2,hFshape] at he2
  rw [hFshape] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨E,n,s4,_hs3,hE,hn,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 3 5 v G w n
    (by decide) (by decide) hv hG hw hn hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.1] at hy3
  rw [hthird.2] at tail3
  obtain ⟨F5,p,s5,_hs4,hF5,hp,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 5 1 w E n p
    (by decide) (by decide) hw hE hn hp hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  rw [hfourth.2] at tail4
  obtain ⟨F6,r,_s6,_hs5,_hF6,hr,hy5,he5,_tail5⟩ := overflow_uncons tail4
  have hfifth := growing_source_balance 1 2 n F5 p r
    (by decide) (by decide) hn hF5 hp hr hy4 he4 hy5
  rw [hfifth.2,hfifth.1] at he5
  rw [hfifth.1] at hy5
  have hbound := growing_output_bounds 2 p 0 F6 r hp hr hy5 he5
  omega

private theorem six_six_zero_seventh_growing_tail
    (K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 7≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[6,6,3,8,6,3,0]) :
    OverflowTail [6,3,8,6,3,0] (segment q 1 6) 15 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[6,6,3,8] at hp4
  have hzero := (growing_four_frame 6 6 3 8 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 6 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 6=[6,3,8,6,3,0] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

theorem actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,6,0]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 7≤K := by omega
  have hip := ((zeroSeventhImage% image_seven) q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=12 at hh
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 7 [12,12,6,16,12,6,0] ha hK ho hip
  have hprefix := twelve_zero_tail_nongrowing_source (wordPrefix q 7) hno
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hprefix
  change wordPrefix (columnSum u K) 4=[6,6,3,8] at hp4
  obtain ⟨e,J,he,_hJ,hJK,_hw2,hcols2,hgrow,_hage⟩ :=
    actual_six_six_selected_growing_predecessor (t-1) K 0 1 u
      (by omega) (by decide) (by decide) hu hp4
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  change DecimalDigits.carry z J=1 at hgrow
  have hJ : 7≤J := by omega
  have hpz := ((zeroSeventhImage% image_seven) z J K u (by omega) hcols2).trans hprefix
  have htail := six_six_zero_seventh_growing_tail J z hza hJ hgrow hpz
  exact six_six_zero_seventh_growing_impossible (segment z 1 6) htail

end Actual196TwelveTwelveSixteenZeroSeventh

#print axioms Actual196TwelveTwelveSixteenZeroSeventh.actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible

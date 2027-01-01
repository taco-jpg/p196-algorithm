import Lean
import P196.Actual196TwelveTwelveSixteenZeroSeventh

/-!
Exact SAME-ancestor continuation for the first-family lower-head zero-sixth branch.
The first four accepted scalar balances and seven-cell transport are reused.
All canonical widths, full column maps and strict earlier ages remain explicit.
-/
namespace Actual196SixThirteenFirstFamilyZeroSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem zero_after_one_source
    (n A p r : Nat) (hn : n<2) (hA : A<19) (hp : p<2) (hr : r<2)
    (hy : SevenColumn.carry A r=p)
    (he : 0=SevenColumn.lowDigit A n+SevenColumn.lowDigit (1+9*n) p) :
    n=1 ∧ A=9 ∧ p=0 ∧ r=0 ∧ SevenColumn.carry A n=1 := by
  have _hr_preserved := hr
  have hn1 : n=1 := by
    by_cases hn0 : n=0
    · have he0 := he
      simp only [hn0,SevenColumn.lowDigit] at he0
      omega
    · omega
  have hp0 : p=0 := by
    have he1 := he
    simp only [hn1,SevenColumn.lowDigit] at he1
    omega
  have hA9 : A=9 := by
    have he1 := he
    simp only [hn1,hp0,SevenColumn.lowDigit] at he1
    omega
  have hr0 : r=0 := by
    have hy0 := hy
    simp only [hA9,hp0,SevenColumn.carry] at hy0
    omega
  refine ⟨hn1,hA9,hp0,hr0,?_⟩
  simp [hn1,hA9,SevenColumn.carry]

private theorem high_after_nine_source
    (T A z : Nat) (hT12 : 12≤T) (hT17 : T≤17)
    (hA : A<19) (hz : z<2) (hy : SevenColumn.carry A z=0)
    (he : T=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 9 0) :
    A=T-10 := by
  have _bounds_preserved : T≤17 ∧ A<19 ∧ z<2 := ⟨hT17,hA,hz⟩
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem zero_sixth_growing_tail
    (T : Nat) (hT12 : 12≤T) (hT17 : T≤17) (s : List Nat)
    (h : OverflowTail [6,3,8,6,0,T] s 15 1 1) :
    ∃ u v w, u<2 ∧ v<2 ∧ w<2 ∧ u≤v ∧
      s=[9*u,3+9*v,5+9*w,10,9,T-10] := by
  obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨F,v,s2,hs1,hF,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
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
  obtain ⟨G,w,s3,hs2,hG,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := (zeroSeventhAccepted% three_seven_after_zero_nine_source)
    0 F u v w (by decide) hF hu hv hw hfirst.2.2 hy2 he1
  have hFshape : F=3+9*v := by simpa using hsecond.1
  rw [hsecond.2,hFshape] at he2
  rw [hFshape] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨E,n,s4,hs3,hE,hn,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 3 5 v G w n
    (by decide) (by decide) hv hG hw hn hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.1] at hy3
  rw [hthird.2] at tail3
  obtain ⟨F5,p,s5,hs4,hF5,hp,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 5 1 w E n p
    (by decide) (by decide) hw hE hn hp hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  rw [hfourth.2] at tail4
  obtain ⟨F6,r,s6,hs5,hF6,hr,hy5,he5,tail5⟩ := overflow_uncons tail4
  have hz := zero_after_one_source n F5 p r hn hF5 hp hr hy5 he4
  have hterminal : ∃ z, z<2 ∧ SevenColumn.carry F6 z=r := by
    cases tail5 with
    | nil hterm => exact hterm
  obtain ⟨z,hzbit,hy6⟩ := hterminal
  rw [hz.2.2.2.1] at hy6
  rw [hz.2.2.2.2,hz.2.1,hz.2.2.2.1] at he5
  have hlast := high_after_nine_source T F6 z hT12 hT17 hF6 hzbit hy6 he5
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨u,v,w,hu,hv,hw,hfirst.2.2,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hfirst.1,hFshape,
    hthird.1,hfourth.1,hz.1,hz.2.1,hlast]

private theorem six_six_zero_seventh_growing_tail
    (T K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 7≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[6,6,3,8,6,0,T]) :
    OverflowTail [6,3,8,6,0,T] (segment q 1 6) 15 1 1 := by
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
  change segment (nextColumns q K) 1 6=[6,3,8,6,0,T] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail


def ZeroSixthGrowingHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 8≤L ∧ 12≤T ∧ T≤17 ∧
  wordPrefix (columnSum d L) 7=[6,6,3,8,6,0,T] ∧
  ∃ e K u v w,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    u<2 ∧ v<2 ∧ w<2 ∧ u≤v ∧
    wordPrefix (columnSum e K) 7=[15,9*u,3+9*v,5+9*w,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    t-1<t

theorem actual_six_six_zero_sixth_growing_history
    (t L T : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hT12 : 12≤T) (hT17 : T≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,6,3,8,6,0,T]) :
    ZeroSixthGrowingHistory t L T d := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[6,6,3,8] at hp4
  obtain ⟨e,K,he,_hK,hKL,hw,hcols,hgrow,hage⟩ :=
    actual_six_six_selected_growing_predecessor t L 0 1 d
      (by omega) (by decide) (by decide) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 7≤K := by omega
  have hip := ((zeroSeventhImage% image_seven) q K L d (by omega) hcols).trans hp
  have htail := six_six_zero_seventh_growing_tail T K q ha hK hgrow hip
  obtain ⟨u,v,w,hu,hv,hwbit,huv,hs⟩ :=
    zero_sixth_growing_tail T hT12 hT17 _ htail
  have hpimage4 := congrArg (fun xs : List Nat => xs.take 4) hip
  change wordPrefix (nextColumns q K) 4=[6,6,3,8] at hpimage4
  have hhead := (growing_four_frame 6 6 3 8 (by decide) (by decide)
    q K ha (by omega) hgrow hpimage4).1
  have hwhole : wordPrefix q 7=[15,9*u,3+9*v,5+9*w,10,9,T-10] := by
    change q 0::segment q 1 6=_
    rw [hhead,hs]
  exact ⟨hd,hL,hT12,hT17,hp,e,K,u,v,w,he,hKL,hK,hw,hcols,
    hgrow,hu,hv,hwbit,huv,hwhole,htail,hage⟩

private theorem twelve_one_high_nongrowing_source
    (R : Nat) (hR5 : 5≤R) (hR15 : R≤15) (hR9 : R≠9)
    (s : List Nat)
    (h : NoOverflow [12,12,6,16,12,1,R] s 0 0) :
    s=[6,6,3,8,6,0,10+R/2] := by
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
  have h5 : A5=0 ∧ z5=1 ∧ SevenColumn.carry A5 0=0 := by
    simpa using nongrowing_inverse_unique 1 A5 0 0 z5
      (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
  rw [h5.2.2,h5.2.1] at tail5
  obtain ⟨A6,z6,_s7,hs6,hA6,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
  have h6 : A6=10+R/2 :=
    (nongrowing_inverse_unique R A6 0 1 z6
      (by omega) (by omega) hR9 hA6 (by decide) hz6 hy6 he6).1
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6]


def OneHighSeventhTwoStepHistory
    (t L R : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 8≤L ∧ 5≤R ∧ R≤15 ∧ R≠9 ∧
  wordPrefix (columnSum d L) 7=[12,12,6,16,12,1,R] ∧
  ∃ u K,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    nextWidth (columnSum u K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum u K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    NoOverflow [12,12,6,16,12,1,R] (wordPrefix (columnSum u K) 7) 0 0 ∧
    wordPrefix (columnSum u K) 7=[6,6,3,8,6,0,10+R/2] ∧
    ZeroSixthGrowingHistory (t-1) K (10+R/2) u ∧ t-1<t

theorem actual_twelve_twelve_one_high_seventh_history
    (t L R : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hR5 : 5≤R) (hR15 : R≤15) (hR9 : R≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,1,R]) :
    OneHighSeventhTwoStepHistory t L R d := by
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
  have hno := nongrowing_prefix q K 7 [12,12,6,16,12,1,R] ha hK ho hip
  have hprefix := twelve_one_high_nongrowing_source R hR5 hR15 hR9 _ hno
  have hist := actual_six_six_zero_sixth_growing_history
    (t-1) K (10+R/2) u (by omega) (by omega) (by omega) hu hprefix
  exact ⟨hd,hL,hR5,hR15,hR9,hp,u,K,hu,hKL,hw,hcols,ho,hno,hprefix,hist,by omega⟩

theorem actual_first_family_zero_sixth_history
    (t L n c : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hn : n<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,1,5+n+9*c]) :
    OneHighSeventhTwoStepHistory t L (5+n+9*c) d := by
  exact actual_twelve_twelve_one_high_seventh_history
    t L (5+n+9*c) d hL (by omega) (by omega) (by omega) hd hp

end Actual196SixThirteenFirstFamilyZeroSixth

#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_six_six_zero_sixth_growing_history
#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_twelve_twelve_one_high_seventh_history
#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_first_family_zero_sixth_history

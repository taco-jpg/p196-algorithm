import Lean
import P196.Actual196SixThirteenOneNineFirstFamily

/-!
The first-family branch with actual predecessor
[12,12,6,16,12,10,5] is impossible.
The seven-cell transport and first four scalar balances are credited to
Actual196TwelveTwelveSixteenZeroSeventh; the final two-cell bound is generalized.
No complete first-family or actual196 conclusion is asserted.
-/
namespace Actual196SixThirteenFirstFamilyTailDrop

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh
open Actual196SixThirteenOneNineFirstFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem six_six_small_sixth_seventh_bound
    (S T : Nat) (hS2 : 2≤S) (hS9 : S≤9) (s : List Nat)
    (h : OverflowTail [6,3,8,6,S,T] s 15 1 1) : S≤T+2 := by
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
  have he4' : 1+(S-1)=SevenColumn.lowDigit F5 n+
      SevenColumn.lowDigit (1+9*n) p := by omega
  have hfifth := growing_source_balance 1 (S-1) n F5 p r
    (by omega) (by omega) hn hF5 hp hr hy4 he4' hy5
  rw [hfifth.2,hfifth.1] at he5
  rw [hfifth.1] at hy5
  have hbound := growing_output_bounds (S-1) p T F6 r hp hr hy5 he5
  omega

private theorem six_six_small_seventh_growing_tail
    (S T K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 7≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[6,6,3,8,6,S,T]) :
    OverflowTail [6,3,8,6,S,T] (segment q 1 6) 15 1 1 := by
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
  change segment (nextColumns q K) 1 6=[6,3,8,6,S,T] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

theorem actual_six_six_small_sixth_seventh_bound
    (t L S T : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hS2 : 2≤S) (hS9 : S≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,6,3,8,6,S,T]) : S≤T+2 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[6,6,3,8] at hp4
  obtain ⟨e,K,he,_hK,hKL,_hw,hcols,hgrow,_hage⟩ :=
    actual_six_six_selected_growing_predecessor t L 0 1 d
      (by omega) (by decide) (by decide) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 7≤K := by omega
  have hip := ((zeroSeventhImage% image_seven) q K L d (by omega) hcols).trans hp
  have htail := six_six_small_seventh_growing_tail S T K q ha hK hgrow hip
  exact six_six_small_sixth_seventh_bound S T hS2 hS9 _ htail

private theorem twelve_ten_five_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [12,12,6,16,12,10,5] s 0 0) :
    s=[6,6,3,8,6,5,2] := by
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
  have h5 : A5=5 ∧ z5=0 ∧ SevenColumn.carry A5 0=0 := by
    simpa using nongrowing_inverse_unique 10 A5 0 0 z5
      (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
  rw [h5.2.2,h5.2.1] at tail5
  obtain ⟨A6,z6,_s7,hs6,hA6,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
  have h6 : A6=2 ∧ z6=1 ∧ SevenColumn.carry A6 0=0 := by
    simpa using nongrowing_inverse_unique 5 A6 0 0 z6
      (by decide) (by decide) (by decide) hA6 (by decide) hz6 hy6 he6
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6.1]

theorem actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,10,5]) : False := by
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
  have hno := nongrowing_prefix q K 7 [12,12,6,16,12,10,5] ha hK ho hip
  have hprefix := twelve_ten_five_nongrowing_source (wordPrefix q 7) hno
  have hbound := actual_six_six_small_sixth_seventh_bound
    (t-1) K 5 2 u (by omega) (by decide) (by decide) hu hprefix
  omega

theorem actual_first_family_lower_head_tail_bits
    (t L n b c : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hn : n<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=
      [12,12,6,16,12,1+9*b,5+n+9*c]) :
    b=0 ∨ n=1 ∨ c=1 := by
  by_cases hb0 : b=0
  · exact Or.inl hb0
  · have hb1 : b=1 := by omega
    by_cases hn1 : n=1
    · exact Or.inr (Or.inl hn1)
    · have hn0 : n=0 := by omega
      by_cases hc1 : c=1
      · exact Or.inr (Or.inr hc1)
      · have hc0 : c=0 := by omega
        have hbad : wordPrefix (columnSum d L) 7=[12,12,6,16,12,10,5] := by
          simpa only [hb1,hn0,hc0,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using hp
        exact False.elim
          (actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible t L d hL hd hbad)

end Actual196SixThirteenFirstFamilyTailDrop

#print axioms Actual196SixThirteenFirstFamilyTailDrop.six_six_small_sixth_seventh_bound
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_six_six_small_sixth_seventh_bound
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_first_family_lower_head_tail_bits

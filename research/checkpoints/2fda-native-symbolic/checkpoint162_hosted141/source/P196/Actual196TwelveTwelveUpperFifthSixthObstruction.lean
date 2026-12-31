import Lean
import P196.Actual196TwelveTwelveLowFifthRestriction

/-!
Actual upper-bit ancestor obstruction for the remaining selected families.
The two predecessor words are the SAME canonical words returned by the
existing actual predecessor interfaces. The source-nine exception is kept
as the explicit D != 9 premise. Existing carry and growing balances are reused.
-/
namespace Actual196TwelveTwelveUpperFifthSixthObstruction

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

macro "upperSixthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

private theorem prefix_six (q : Nat → Nat) :
    wordPrefix q 6=[q 0,q 1,q 2,q 3,q 4,q 5] := by
  rfl

private theorem image_six (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  rw [prefix_six,prefix_six,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega),
    hcols 5 (by omega)]

private theorem nongrowing_large_reverse_one_source
    (D B z : Nat) (hD : 6≤D) (hne : D≠9) (hz : z<2)
    (hy : SevenColumn.carry B z=1)
    (he : D=SevenColumn.lowDigit B 0+SevenColumn.lowDigit B z) :
    13≤B := by
  by_cases hB : 13≤B
  · exact hB
  · have hsmall : B≤12 := by omega
    have hz01 : z=0 ∨ z=1 := by omega
    have hBcases : B=9 ∨ B=10 ∨ B=11 ∨ B=12 := by
      unfold SevenColumn.carry at hy
      omega
    rcases hBcases with rfl|rfl|rfl|rfl <;>
      rcases hz01 with rfl|rfl
    all_goals simp_all [SevenColumn.carry,SevenColumn.lowDigit]
    all_goals omega

private theorem twelve_upper_nongrowing_source
    (D : Nat) (s : List Nat) (hD : 6≤D) (hne : D≠9)
    (h : NoOverflow [12,12,6,16,13,D] s 0 0) :
    ∃ B, s=[6,6,3,8,6,B] ∧ 13≤B := by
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
  have h4 : A4=6 ∧ z4=1 ∧ SevenColumn.carry A4 0=0 := by
    simpa using nongrowing_inverse_unique 13 A4 0 0 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨B,z5,s6,hs5,_hB,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hlarge := nongrowing_large_reverse_one_source D B z5 hD hne hz5 hy5 he5
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨B,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem six_six_three_eight_six_growing_bound
    (B : Nat) (s : List Nat)
    (h : OverflowTail [6,3,8,6,B] s 15 1 1) : B≤11 := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨F,v,s2,_hs1,hF,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hshift : SevenColumn.lowDigit 15 u=SevenColumn.lowDigit 12 u+3 := by
    have hu01 : u=0 ∨ u=1 := by omega
    rcases hu01 with rfl|rfl <;> decide +kernel
  have hthree : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u := by
    rw [hshift] at he0
    omega
  have hfirst := (upperSixthAccepted% three_after_twelve_source)
    A u v hA hu hv hy1 hthree
  rw [hfirst.2.1,hfirst.1] at he1
  rw [hfirst.2.1] at tail1
  obtain ⟨G,w,s3,_hs2,hG,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := (upperSixthAccepted% three_seven_after_zero_nine_source)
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
  obtain ⟨F5,p,_s5,_hs4,_hF5,hp,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 5 1 w E n p
    (by decide) (by decide) hw hE hn hp hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  exact (growing_output_bounds 1 n B F5 p hn hp hy4 he4).2

private theorem six_six_three_eight_six_tail
    (B K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 6≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[6,6,3,8,6,B]) :
    OverflowTail [6,3,8,6,B] (segment q 1 5) 15 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[6,6,3,8] at hp4
  have hzero := (growing_four_frame 6 6 3 8 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 5 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 5=[6,3,8,6,B] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

theorem actual_twelve_twelve_upper_fifth_sixth_impossible
    (t L D : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hD : 6≤D) (hne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,13,D]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip := (image_six q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=12 at hh
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 6 [12,12,6,16,13,D] ha hK ho hip
  obtain ⟨B,hprefix,hlarge⟩ :=
    twelve_upper_nongrowing_source D (wordPrefix q 6) hD hne hno
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hprefix
  change wordPrefix (columnSum u K) 4=[6,6,3,8] at hp4
  obtain ⟨e,J,he,_hJ,hJK,_hw2,hcols2,hgrow,_hage⟩ :=
    actual_six_six_selected_growing_predecessor (t-1) K 0 1 u
      (by omega) (by decide) (by decide) hu hp4
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  change DecimalDigits.carry z J=1 at hgrow
  have hJ : 6≤J := by omega
  have hpz := (image_six z J K u (by omega) hcols2).trans hprefix
  have htail := six_six_three_eight_six_tail B J z hza hJ hgrow hpz
  have hsmall := six_six_three_eight_six_growing_bound B (segment z 1 5) htail
  omega

end Actual196TwelveTwelveUpperFifthSixthObstruction

#print axioms Actual196TwelveTwelveUpperFifthSixthObstruction.actual_twelve_twelve_upper_fifth_sixth_impossible

import Lean
import P196.Actual196SixThirteenFirstFamilyZeroSixth
import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

/-!
Two actual head-fifteen obstructions refine the SAME zero-sixth first-family history.
The accepted seven-ten growing entrance is reused, with all genuine predecessors.
No complete first-family or actual196 conclusion is asserted.
-/
namespace Actual196FirstFamilyZeroSixthThirdRestriction

open Actual196SixThirteenFirstFamilyZeroSixth
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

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


private theorem image_four_local
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hmap : ∀ j, j<L → nextColumns q K j=columnSum d L j) :
    wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,nextColumns q K 3]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]

private theorem seven_ten_selected_growing_bounds
    (a b : Nat) (s : List Nat)
    (h : OverflowTail [10,a,b] s 16 1 1)
    (hs : s.headD 0=12) :
    2≤a ∧ a≤13 ∧ (a=5 → b≤12) := by
  obtain ⟨A,z,s1,hs0,_hA,_hz,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  obtain ⟨B,u,s2,_hs1,hB,hu,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  have hz1 : z=1 := by
    rw [hA12] at hy1
    unfold SevenColumn.carry at hy1
    omega
  rw [hA12,hz1] at hy1
  rw [hlowA,hA12] at he1
  rw [hlowA] at tail1
  have hbnd := growing_output_bounds 3 1 a B u (by decide) hu hy1 he1
  refine ⟨by omega,hbnd.2,?_⟩
  intro ha5
  rw [ha5] at he1
  obtain ⟨C,v,_s3,_hs2,_hC,hv,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hform := growing_source_balance 3 2 1 B u v
    (by decide) (by decide) (by decide) hB hu hv hy1 he1 hy2
  rw [hform.2,hform.1] at he2
  rw [hform.1] at hy2
  exact (growing_output_bounds 2 u b C v hu hv hy2 he2).2

private theorem fifteen_zero_nongrowing_tail
    (A B : Nat) (s : List Nat)
    (h : NoOverflow [15,0,A,B] s 0 0) :
    ∃ r, s=7::10::r ∧ NoOverflow [A,B] r 1 0 := by
  obtain ⟨C,z,s1,hs0,hC,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : C=7 ∧ z=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 15 C 0 0 z
      (by decide) (by decide) (by decide) hC (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨D,u,s2,hs1,hD,hu,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one) D u hD hu hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  refine ⟨s2,?_,tail1⟩
  rw [hs0,hs1,h0.1,h1.1]

private theorem fifteen_zero_three_nongrowing_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [15,0,3,B] s 0 0) :
    ∃ r, s=7::10::1::r := by
  obtain ⟨r,hs,tail⟩ := fifteen_zero_nongrowing_tail 3 B s h
  obtain ⟨C,z,s1,hs1,hC,hz,hy,he,_tail1⟩ := nongrowing_uncons tail
  have hC1 : C=1 :=
    (nongrowing_inverse_unique 3 C 1 0 z
      (by decide) (by decide) (by decide) hC (by decide) hz hy he).1
  refine ⟨s1,?_⟩
  rw [hs,hs1,hC1]

private theorem fifteen_zero_twelve_fourteen_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [15,0,12,14] s 0 0) :
    s=[7,10,5,17] := by
  obtain ⟨r,hs,tail⟩ := fifteen_zero_nongrowing_tail 12 14 s h
  obtain ⟨C,z,s1,hs1,hC,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail
  have hC5 : C=5 ∧ z=1 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 12 C 1 0 z
      (by decide) (by decide) (by decide) hC (by decide) hz hy1 he1
  rw [hC5.2.2,hC5.2.1] at tail1
  obtain ⟨D,u,s2,hs2,hD,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hD17 : D=17 :=
    (nongrowing_inverse_unique 14 D 0 1 u
      (by decide) (by decide) (by decide) hD (by decide) hu hy2 he2).1
  have hs2nil : s2=[] := by cases tail2 <;> rfl
  rw [hs,hs1,hs2,hs2nil,hC5.1,hD17]

theorem actual_fifteen_zero_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,0,3]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have hp4 : wordPrefix (columnSum d L) 4=[15,0,3,columnSum d L 3] := by
    have h0 : columnSum d L 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
    have h1 : columnSum d L 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
    have h2 : columnSum d L 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]=_
    rw [h0,h1,h2]
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := (image_four_local q K L d (by omega) hmapu).trans hp4
  have hno := nongrowing_prefix q K 4 [15,0,3,columnSum d L 3] hqa (by omega) hng hip
  obtain ⟨r,hs⟩ := fifteen_zero_three_nongrowing_source (columnSum d L 3) _ hno
  have hpU3 := congrArg (fun xs : List Nat => xs.take 3) hs
  change wordPrefix q 3=[7,10,1] at hpU3
  have hpU4 : wordPrefix q 4=[7,10,1,q 3] := by
    have h0 : q 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) hpU3
    have h1 : q 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) hpU3
    have h2 : q 2=1 := congrArg (fun xs : List Nat => xs.getD 2 0) hpU3
    change [q 0,q 1,q 2,q 3]=_
    rw [h0,h1,h2]
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hipG := (image_four_local z J K u (by omega) hmape).trans hpU4
  have hframe := growing_four_frame 7 10 1 (q 3)
    (by decide) (by decide) z J hza (by omega) hgrow hipG
  have hsecond : z 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hsource : (segment z 1 3).headD 0=12 := hsecond
  have hbound := seven_ten_selected_growing_bounds 1 (q 3) _ hframe.2 hsource
  omega

theorem actual_fifteen_zero_twelve_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,0,12,14]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := (image_four_local q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 4 [15,0,12,14] hqa (by omega) hng hip
  have hpU := fifteen_zero_twelve_fourteen_nongrowing_source _ hno
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hipG := (image_four_local z J K u (by omega) hmape).trans hpU
  have hframe := growing_four_frame 7 10 5 17
    (by decide) (by decide) z J hza (by omega) hgrow hipG
  have hsecond : z 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hsource : (segment z 1 3).headD 0=12 := hsecond
  have hbound := seven_ten_selected_growing_bounds 5 17 _ hframe.2 hsource
  have h17 := hbound.2.2 rfl
  omega

def UpperThirdZeroSixthHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  ZeroSixthGrowingHistory t L T d ∧
  ∃ e K u w,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    u<2 ∧ w<2 ∧ (u=0 → w=0) ∧
    wordPrefix (columnSum e K) 7=[15,9*u,12,5+9*w,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    t-1<t

theorem refine_zero_sixth_upper_third
    (t L T : Nat) (d : Nat → Nat)
    (old : ZeroSixthGrowingHistory t L T d) :
    UpperThirdZeroSixthHistory t L T d := by
  obtain ⟨e,K,u,v,w,he,hKL,hK,hnext,hmap,hgrow,hu,hv,hw,huv,hp,htail,hage⟩ :=
    old.2.2.2.2.2
  have hv1 : v=1 := by
    by_cases hv0 : v=0
    · have hu0 : u=0 := by omega
      have hp3 := congrArg (fun xs : List Nat => xs.take 3) hp
      have hbad : wordPrefix (columnSum e K) 3=[15,0,3] := by
        simpa only [hu0,hv0,Nat.mul_zero,Nat.add_zero] using hp3
      exact False.elim (actual_fifteen_zero_three_impossible (t-1) K e (by omega) he hbad)
    · omega
  have hsmall : u=0 → w=0 := by
    intro hu0
    by_cases hw0 : w=0
    · exact hw0
    · have hw1 : w=1 := by omega
      have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
      have hbad : wordPrefix (columnSum e K) 4=[15,0,12,14] := by
        simpa only [hu0,hv1,hw1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp4
      exact False.elim (actual_fifteen_zero_twelve_fourteen_impossible
        (t-1) K e (by omega) he hbad)
  have hfinal : wordPrefix (columnSum e K) 7=[15,9*u,12,5+9*w,10,9,T-10] := by
    simpa only [hv1,Nat.mul_one] using hp
  exact ⟨old,e,K,u,w,he,hKL,hK,hnext,hmap,hgrow,hu,hw,hsmall,hfinal,htail,hage⟩

end Actual196FirstFamilyZeroSixthThirdRestriction

#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_three_impossible
#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_twelve_fourteen_impossible
#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third

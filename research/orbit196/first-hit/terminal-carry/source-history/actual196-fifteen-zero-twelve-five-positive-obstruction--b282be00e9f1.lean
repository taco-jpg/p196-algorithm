import Lean
import P196.Actual196FirstFamilyZeroSixthUpperHead

/-!
Positive-fifth generalization of the existing exact [15,0,12,5,10] obstruction.
The first four nongrowing balances, SAME actual two-predecessor entrance,
image transport and twelve-after-two scalar are reused from UpperHead.
Only the fifth-column inequality is generalized; no old scalar is reproved.
-/
namespace Actual196FifteenZeroTwelveFivePositiveObstruction

open Actual196SixThirteenFirstFamilyZeroSixth
open Actual196FirstFamilyZeroSixthThirdRestriction
open Actual196FirstFamilyZeroSixthUpperHead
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

macro "firstPUpperHeadAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstFamilyZeroSixthUpperHead
    (`Actual196FirstFamilyZeroSixthUpperHead ++ n.getId)))

private theorem fifteen_zero_twelve_five_positive_nongrowing_source
    (B : Nat) (hB1 : 1≤B) (s : List Nat)
    (h : NoOverflow [15,0,12,5,B] s 0 0) :
    ∃ D, s=[7,10,5,12,D] ∧ 10≤D := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=5 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 12 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=12 ∧ z3=1 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 5 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨D,z4,s5,hs4,_hD,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hD10 : 10≤D := by
    by_cases hlarge : 10≤D
    · exact hlarge
    · have hy := hy4
      unfold SevenColumn.carry at hy
      have hD9 : D=9 := by omega
      have hz41 : z4=1 := by omega
      have hB0 : B=0 := by
        simpa only [hD9,hz41,SevenColumn.lowDigit] using he4
      omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨D,?_,hD10⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]
  all_goals rfl

private theorem seven_ten_five_twelve_growing_bound
    (D : Nat) (s : List Nat)
    (h : OverflowTail [10,5,12,D] s 16 1 1)
    (hs : s.headD 0=12) :
    D≤9 := by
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
  obtain ⟨C,v,s3,_hs2,hC,hv,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hform := growing_source_balance 3 2 1 B u v
    (by decide) (by decide) (by decide) hB hu hv hy1 he1 hy2
  rw [hform.2,hform.1] at he2
  rw [hform.2] at tail2
  obtain ⟨E,w,_s4,_hs3,_hE,hw,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hc := (firstPUpperHeadAccepted% twelve_after_two_source)
    u C v w hu hC hv hw hy3 he2
  rw [hc.2.2.2.2,hc.2.1,hc.2.2.2.1] at he3
  change D=SevenColumn.lowDigit E 0+0 at he3
  have hrem : SevenColumn.lowDigit E 0<10 := Nat.mod_lt _ (by decide)
  omega

theorem actual_fifteen_zero_twelve_five_positive_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 1≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,12,5,B]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,_hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := ((firstPUpperHeadAccepted% image_five_local)
    q K L d (by omega) hmapu).trans hp
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 5 [15,0,12,5,B] hqa (by omega) hng hip
  obtain ⟨D,hpU,hD⟩ := fifteen_zero_twelve_five_positive_nongrowing_source B hB _ hno
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hipG := ((firstPUpperHeadAccepted% image_five_local)
    z J K u (by omega) hmape).trans hpU
  have htail := actual_overflowTail z J 1 4 hza (by decide) hJ hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns z J) 1 4) (segment z 1 4)
    (z 0) (SevenColumn.carry (z 0) 0) 1 at htail
  have hhead : z 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hep
  have hsecond : z 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hrest := congrArg List.tail hipG
  change segment (nextColumns z J) 1 4=[10,5,12,D] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hsource : (segment z 1 4).headD 0=12 := hsecond
  have hbound := seven_ten_five_twelve_growing_bound D _ htail hsource
  omega

end Actual196FifteenZeroTwelveFivePositiveObstruction

#print axioms Actual196FifteenZeroTwelveFivePositiveObstruction.actual_fifteen_zero_twelve_five_positive_impossible

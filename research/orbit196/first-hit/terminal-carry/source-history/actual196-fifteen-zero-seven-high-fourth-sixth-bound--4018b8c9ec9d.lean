import Lean
import P196.Actual196TwelveTwelveLowerFifthSixthBound
import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

/-!
A selected high fourth and low fifth force a small sixth column in the
SAME actual head-fifteen history. The actual predecessor transport and
tail scaffold are attributed to the accepted UpperFifthThirdOne module.
The final reverse-one emission bound is imported from LowerFifthSixthBound.
All source-nine alternatives remain in the imported scalar bounds.
This excludes only the selected final high-bit arm, not the whole family.
-/
namespace Actual196FifteenZeroSevenHighFourthSixthBound

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "zeroSevenSixthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowerFifthSixthBound
    (`Actual196TwelveTwelveLowerFifthSixthBound ++ n.getId)))

private theorem fifteen_zero_seven_high_fourth_nongrowing_source
    (D : Nat) (s : List Nat)
    (h : NoOverflow [15,0,7,15,5,D] s 0 0) :
    ∃ F z, s=[7,10,3,7,12,F] ∧ F<19 ∧ z<2 ∧
      SevenColumn.carry F z=1 ∧
      D=SevenColumn.lowDigit F 1+SevenColumn.lowDigit F z := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one)
    A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=3 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 7 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=7 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 15 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=12 ∧ z4=1 ∧ SevenColumn.carry A4 0=1 := by
    simpa using nongrowing_inverse_unique 5 A4 0 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z,s6,hs5,hF,hz,hy,he,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,z,?_,hF,hz,hy,he⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem seven_ten_three_seven_twelve_growing_upper
    (F : Nat) (s : List Nat)
    (h : OverflowTail [10,3,7,12,F] s 16 1 1)
    (hs : s.headD 0=12) : F≤15 := by
  obtain ⟨A,_z,s1,hs0,_hA,_hz,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  obtain ⟨B,u,s2,_hs1,hB,hu,_hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlowA,hA12] at he1
  rw [hlowA] at tail1
  obtain ⟨D,v,s3,_hs2,hD,hv,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hBform := (upperThirdAccepted% three_after_twelve_source)
    B u v hB hu hv hy2 he1
  rw [hBform.2.1,hBform.1] at he2
  rw [hBform.2.1] at tail2
  obtain ⟨E,w,s4,_hs3,hE,hw,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hDform := (upperThirdAccepted% three_seven_after_zero_nine_source)
    1 D u v w (by decide) hD hu hv hw hBform.2.2 hy3 he2
  have hDvalue : D=7+9*v := hDform.1
  rw [hDform.2,hDvalue] at he3
  rw [hDform.2] at tail3
  rw [hDvalue] at hy3
  obtain ⟨G,n,_s5,_hs4,_hG,hn,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have hEform := growing_source_balance 7 5 v E w n
    (by decide) (by decide) hv hE hw hn hy3 he3 hy4
  rw [hEform.2,hEform.1] at he4
  rw [hEform.1] at hy4
  have hbound := growing_output_bounds 5 w F G n hw hn hy4 he4
  exact hbound.2

theorem actual_fifteen_zero_seven_high_fourth_sixth_upper
    (t L D : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,5,D]) : D≤12 := by
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have hLeq : L=6 := by omega
      have hreflection := columnSum_symmetric d L 1 (by omega)
      have hindex : L-1-1=4 := by omega
      rw [hindex] at hreflection
      have h1 : columnSum d L 1=0 :=
        congrArg (fun xs : List Nat => xs.getD 1 0) hp
      have h4 : columnSum d L 4=5 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hp
      omega
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := ((upperThirdPrior% image_six) q K L d hL hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,15,5,D]
    hqa (by omega) hng hip
  obtain ⟨F,n,hup6,_hF,hn,hreverse,hemit⟩ :=
    fifteen_zero_seven_high_fourth_nongrowing_source D (wordPrefix q 6) hno
  let r := columnSum e J
  have hra : Admissible J r := canonical_admissible _ _ _ he
  have hJ6 : 6≤J := by omega
  have hip1 := ((upperThirdPrior% image_six) r J K u (by omega) hmape).trans hup6
  have htail := actual_overflowTail r J 1 5 hra (by decide) hJ6 hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns r J) 1 5) (segment r 1 5)
    (r 0) (SevenColumn.carry (r 0) 0) 1 at htail
  have hhead : r 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hep
  have hsecond : r 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hrest := congrArg List.tail hip1
  change segment (nextColumns r J) 1 5=[10,3,7,12,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hsource : (segment r 1 5).headD 0=12 := hsecond
  have hsmall := seven_ten_three_seven_twelve_growing_upper
    F (segment r 1 5) htail hsource
  exact (zeroSevenSixthAccepted% reverse_one_small_source_upper)
    D F n hsmall hn hreverse hemit

theorem actual_fifteen_zero_seven_high_fourth_last_bit_zero
    (t L b p : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,5,7+b+9*p]) :
    p=0 := by
  have hbound := actual_fifteen_zero_seven_high_fourth_sixth_upper
    t L (7+b+9*p) d hL hd hp
  omega

end Actual196FifteenZeroSevenHighFourthSixthBound

#print axioms Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_sixth_upper
#print axioms Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_last_bit_zero

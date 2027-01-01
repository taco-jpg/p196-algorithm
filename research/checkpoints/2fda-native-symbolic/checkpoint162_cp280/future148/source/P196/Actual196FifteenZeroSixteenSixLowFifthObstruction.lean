import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-! A low fifth-column obstruction for the SAME q=1 ancestry. The B=9 case and the thirteen-after-four scalar are reused from the accepted source. -/
namespace Actual196FifteenZeroSixteenSixLowFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "qOneSixNineAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenSixNineObstruction
    (`Actual196FifteenZeroSixteenSixNineObstruction ++ n.getId)))

private theorem fifteen_zero_sixteen_six_small_nongrowing_source
    (B : Nat) (hB : B≤16) (hBne : B≠9) (s : List Nat)
    (h : NoOverflow [15,0,16,6,B] s 0 0) :
    ∃ E, E≤7 ∧ s=[7,10,7,13,E] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (kOneMainAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=7 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 16 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=13 ∧ z3=0 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 6 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,_hE,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hE9 : E≤9 := by
    have hcarry := hy4
    unfold SevenColumn.carry at hcarry
    omega
  have hEnine : E≠9 := by
    intro hEq
    have hz0 : z4=0 := by
      have hcarry := hy4
      rw [hEq] at hcarry
      unfold SevenColumn.carry at hcarry
      omega
    have hB9 : B=9 := by
      have hem := he4
      rw [hEq,hz0] at hem
      exact hem
    exact hBne hB9
  have hE8 : E≤8 := by omega
  have hlow : SevenColumn.carry E 1=0 := by
    change (E+1)/10=0
    omega
  have hleft := (kOneMainAccepted% low_carry_sum) E 1
  have hright := (kOneMainAccepted% low_carry_sum) E z4
  rw [hlow] at hleft
  rw [hy4] at hright
  have hE7 : E≤7 := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨E,hE7,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]
  all_goals rfl

private theorem seven_ten_seven_thirteen_small_growing_impossible
    (E : Nat) (hE : E≤7)
    (s : List Nat) (h : OverflowTail [10,7,13,E] s 16 1 1)
    (hs : s.headD 0=12) : False := by
  obtain ⟨A,_u,s1,hs0,_hA,_hu,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hlA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlA,hA12] at tail0
  obtain ⟨B,p,s2,_hs1,hB,hp,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hyA : SevenColumn.carry 12 p=1 := by
    change (12+p)/10=1
    omega
  obtain ⟨hBform,hlB⟩ := growing_source_balance 3 4 1 B p r
    (by decide) (by decide) (by decide) hB hp hr hyA he1 hy2
  rw [hlB,hBform] at he2
  rw [hlB] at tail2
  obtain ⟨_D,w,_s4,_hs3,_hD,hw,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hCform := (qOneSixNineAccepted% thirteen_after_four_source)
    C p r w hC hp hr hw hy3 he2
  rw [hCform.2.2,hCform.2.1] at he3
  rw [hCform.2.1] at hy3
  have hrcases : r=0 ∨ r=1 := by omega
  have hwcases : w=0 ∨ w=1 := by omega
  rcases hrcases with rfl|rfl <;>
    rcases hwcases with rfl|rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceMod] at hy3 he3 <;> omega

theorem actual_fifteen_zero_sixteen_six_low_fifth_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : B≤16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6,B]) : False := by
  by_cases hB9 : B=9
  · have hp9 : wordPrefix (columnSum d L) 5=[15,0,16,6,9] := by
      simpa only [hB9] using hp
    exact actual_fifteen_zero_sixteen_six_nine_impossible t L d hL hd hp9
  · have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
      congrArg (fun xs : List Nat => xs.take 2) hp
    have old := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
    obtain ⟨u,K,e,J,hu,he,hKL,_hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
      hng,hgrow,_hup,hep,_hageu,_hagee⟩ := old.2.2.2
    let q := columnSum u K
    let v := columnSum e J
    have hq : Admissible K q := canonical_admissible _ _ _ hu
    have hv : Admissible J v := canonical_admissible _ _ _ he
    change DecimalDigits.carry q K=0 at hng
    change DecimalDigits.carry v J=1 at hgrow
    have hip := ((kOneMainAccepted% image_five) q K L d (by omega) hmapu).trans hp
    have hno := nongrowing_prefix q K 5 [15,0,16,6,B] hq (by omega) hng hip
    obtain ⟨E,hE,hsource⟩ := fifteen_zero_sixteen_six_small_nongrowing_source
      B hB hB9 _ hno
    have hnext := ((kOneMainAccepted% image_five) v J K u (by omega) hmape).trans hsource
    have hf := (kOneMainAccepted% growing_five_frame)
      7 10 7 13 E (by decide) (by decide) v J hv hJ hgrow hnext
    have hv1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
    have hsecond : (segment v 1 4).headD 0=12 := hv1
    exact seven_ten_seven_thirteen_small_growing_impossible E hE _ hf.2 hsecond

end Actual196FifteenZeroSixteenSixLowFifthObstruction

#print axioms Actual196FifteenZeroSixteenSixLowFifthObstruction.actual_fifteen_zero_sixteen_six_low_fifth_impossible

import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-! The fourth-fifteen q=1 arm is excluded using the SAME two actual predecessors. The first three nongrowing cells and the growing balance are reused. -/
namespace Actual196FifteenZeroSixteenFifteenObstruction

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

private theorem fifteen_zero_sixteen_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [15,0,16,15] s 0 0) :
    s=[7,10,7,17] := by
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
  have h3 : A3=17 ∧ z3=1 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 15 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]
  all_goals rfl

private theorem seven_ten_seven_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [10,7,17] s 16 1 1)
    (hs : s.headD 0=12) : False := by
  obtain ⟨A,_u,s1,hs0,_hA,_hu,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hlA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlA,hA12] at tail0
  obtain ⟨B,p,s2,_hs1,hB,hp,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hyA : SevenColumn.carry 12 p=1 := by
    change (12+p)/10=1
    omega
  obtain ⟨hBform,hlB⟩ := growing_source_balance 3 4 1 B p r
    (by decide) (by decide) (by decide) hB hp hr hyA he1 hy2
  rw [hlB,hBform] at he2
  have hlowC : SevenColumn.lowDigit C p<10 := by
    change (C+p)%10<10
    exact Nat.mod_lt _ (by decide)
  have hpcases : p=0 ∨ p=1 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  rcases hpcases with rfl|rfl <;>
    rcases hrcases with rfl|rfl <;>
    simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod]
      at he2 hlowC <;> omega

theorem actual_fifteen_zero_sixteen_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,0,16,15]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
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
  have hip := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 4 [15,0,16,15] hq (by omega) hng hip
  have hsource := fifteen_zero_sixteen_fifteen_nongrowing_source _ hno
  have hnext := (Actual196FourteenSourceEighteenZeroReturn.image_four
    v J K u (by omega) hmape).trans hsource
  have hf := growing_four_frame 7 10 7 17 (by decide) (by decide)
    v J hv (by omega) hgrow hnext
  have hv1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hsecond : (segment v 1 3).headD 0=12 := hv1
  exact seven_ten_seven_seventeen_growing_impossible _ hf.2 hsecond

end Actual196FifteenZeroSixteenFifteenObstruction

#print axioms Actual196FifteenZeroSixteenFifteenObstruction.actual_fifteen_zero_sixteen_fifteen_impossible

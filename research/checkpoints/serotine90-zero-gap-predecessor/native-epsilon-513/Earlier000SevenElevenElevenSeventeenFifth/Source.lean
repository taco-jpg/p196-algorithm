import P196.Actual196FourteenSourceEighteenOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The fourth coefficient seventeen is locally possible after [7,11,11].
Its next coefficient is at most nine. The actual lift uses the accepted
seven-high growing predecessor and requires own width at least six. -/
namespace P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceNineReturnSlice (overflow_uncons growing_four_frame)
open Actual196FourteenSourceEighteenOneGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- This finite local witness prevents claiming a fourth-only upper bound.
It is not an actual orbit witness or a complete admissible folded word. -/
theorem seventeen_fourth_local_witness :
    OverflowTail [11,11,17] [13,7,9] 16 1 1 := by
  refine OverflowTail.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 0) (by decide) (by decide)
    (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨1,by decide,by decide⟩

/-- The surviving fourth-seventeen corner forces a small fifth coefficient. -/
theorem seven_eleven_eleven_seventeen_fifth_upper
    (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,17,v] s 16 1 1) : v ≤ 9 := by
  obtain ⟨A,p,s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨r0,hr0,hrev0⟩ := tail0.outer_carry
  obtain ⟨hAform,hAlow⟩ := growing_source_balance 7 4 1 A p r0
    (by decide) (by decide) (by decide) hA hp hr0 hy0 hv0 hrev0
  rw [hAlow,hAform] at tail0
  obtain ⟨B,q,s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hBform,hBlow⟩ := growing_source_balance 4 7 p B q r1
    (by decide) (by decide) hp hB hq hr1 hy1 hv1 hrev1
  rw [hBlow,hBform] at tail1
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hcorner : q = 0 ∧ r = 1 ∧ C = 9 := by
    have hmod := Nat.mod_lt (C+q) (by decide : 0 < 10)
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hq0,hrOne,hC9⟩ := hcorner
  simp only [hq0,hrOne,hC9,SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  change (9+z)/10 = 1 at hy3
  change v = D%10 + (9+z)%10 at hv3
  have hzOne : z = 1 := by omega
  rw [hzOne] at hv3
  have hmod := Nat.mod_lt D (by decide : 0 < 10)
  omega

/-- An actual [7,11,11,17,v] word of width at least six has v at most nine. -/
theorem actual_seven_eleven_eleven_seventeen_fifth_upper
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,11,11,17,v]) : v ≤ 9 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  obtain ⟨e,K,he,_hw,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L 11 d (by omega) hd h0 h1 (Or.inl rfl)
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hip := himage.trans hp
  have hip4 : wordPrefix (nextColumns q K) 4 = [7,11,11,17] := by
    have hh := congrArg (fun xs : List Nat => xs.take 4) hip
    exact hh
  have hhead : q 0 = 16 :=
    (growing_four_frame 7 11 11 17 (by decide) (by decide)
      q K hq (by omega) ho hip4).1
  have htail := actual_overflowTail q K 1 4 hq (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 4 = [11,11,17,v] at hrest
  rw [hrest,hhead] at htail
  exact seven_eleven_eleven_seventeen_fifth_upper v _ htail

#print axioms seventeen_fourth_local_witness
#print axioms seven_eleven_eleven_seventeen_fifth_upper
#print axioms actual_seven_eleven_eleven_seventeen_fifth_upper
end P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth

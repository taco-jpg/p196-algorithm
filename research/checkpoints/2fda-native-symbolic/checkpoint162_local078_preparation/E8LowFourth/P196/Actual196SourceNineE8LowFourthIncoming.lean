import P196.Actual196FourTenTenSixIncoming

/-!
Two genuine nongrowing predecessors are retained for the SAME low-fifth E8
row [18,2,3,8,8,0]. Their six-column histories force the following predecessor
to grow. All canonical witnesses, equal-width maps, scalar tails and the
earlier growing-source record are retained; the other E8 fourth values are
outside this conditional result.
-/
namespace Actual196SourceNineE8LowFourthIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourTenTenSixIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]

private theorem nine_one_growing_false
    (s : List Nat) (h : OverflowTail [1] s 18 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 9 1 1 a z (by decide) hz hy he
  omega

private theorem eighteen_two_three_low_nongrowing_source
    (s : List Nat) (h : NoOverflow [18,2,3,8,8,0] s 0 0) :
    s = [9,1,1,14,3,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=9 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=1 ∧ z1=0 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=1 ∧ z2=1 ∧ SevenColumn.carry a2 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=14 ∧ z3=0 ∧ SevenColumn.carry a3 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=3 ∧ z4=1 ∧ SevenColumn.carry a4 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=10 ∧ z5=0 ∧ SevenColumn.carry a5 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]

private theorem nine_one_one_low_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,1,1,14,3,10] s 0 0) :
    s = [4,10,10,6,11,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=4 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=10 ∧ z1=1 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=10 ∧ z2=0 ∧ SevenColumn.carry a2 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=6 ∧ z3=1 ∧ SevenColumn.carry a3 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=11 ∧ z4=1 ∧ SevenColumn.carry a4 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=14 ∧ z5=1 ∧ SevenColumn.carry a5 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]

def E8LowFourthIncomingAncestry (t L : Nat) (B : Nat → Nat) : Prop :=
  11≤L ∧
  ∃ C K, Canonical (orbit 196 (t-1)) C K ∧ K=L ∧
    nextWidth (columnSum C K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum C K) K i=columnSum B L i) ∧
    DecimalDigits.carry (columnSum C K) K=0 ∧
    wordPrefix (columnSum C K) 6=[9,1,1,14,3,10] ∧
    NoOverflow [18,2,3,8,8,0] (wordPrefix (columnSum C K) 6) 0 0 ∧
    ∃ D J, Canonical (orbit 196 (t-2)) D J ∧ J=K ∧
      nextWidth (columnSum D J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum D J) J i=columnSum C K i) ∧
      DecimalDigits.carry (columnSum D J) J=0 ∧
      wordPrefix (columnSum D J) 6=[4,10,10,6,11,14] ∧
      NoOverflow [9,1,1,14,3,10] (wordPrefix (columnSum D J) 6) 0 0 ∧
      FourTenTenSixGrowingSource (t-2) J D

theorem actual_eighteen_two_three_low_incoming
    (t L : Nat) (B : Nat → Nat) (hL : 6≤L)
    (hB : Canonical (orbit 196 t) B L)
    (hpB : wordPrefix (columnSum B L) 6=[18,2,3,8,8,0]) :
    E8LowFourthIncomingAncestry t L B := by
  have ht := actual_width_four_positive t L B (by omega) hB
  obtain ⟨C,K,hC,hwC,hmapC⟩ := ZeroGapASecondActual.previous_columns t L B ht hB
  let c := columnSum C K
  have hc : Admissible K c := canonical_admissible _ _ _ hC
  change nextWidth c K=L at hwC
  have hCimage := (image_six c K L B hL hmapC).trans hpB
  have hChead : nextColumns c K 0=18 :=
    congrArg (fun s : List Nat => s.getD 0 0) hCimage
  have hoC := forward_head_gt_ten_nongrowing c K hc (by omega)
  have hKL : K=L := by simpa only [nextWidth,hoC,if_true] using hwC
  have hCtail := nongrowing_prefix c K 6 [18,2,3,8,8,0] hc (by omega) hoC hCimage
  have hpC := eighteen_two_three_low_nongrowing_source _ hCtail
  have hprev := actual_width_four_positive (t-1) K C (by omega) hC
  obtain ⟨D,J,hD,hwD,hmapD⟩ := ZeroGapASecondActual.previous_columns (t-1) K C hprev hC
  have hD' : Canonical (orbit 196 (t-2)) D J := by
    simpa only [Nat.sub_sub] using hD
  let d := columnSum D J
  have hd : Admissible J d := canonical_admissible _ _ _ hD'
  change nextWidth d J=K at hwD
  have hmax : K≤J+1 := by rw [← hwD]; unfold nextWidth; split <;> omega
  have hD0 : nextColumns d J 0=9 := by
    have h0 : c 0=9 := congrArg (fun s : List Nat => s.getD 0 0) hpC
    rw [hmapD 0 (by omega)]
    exact h0
  have hD1 : nextColumns d J 1=1 := by
    have h1 : c 1=1 := congrArg (fun s : List Nat => s.getD 1 0) hpC
    rw [hmapD 1 (by omega)]
    exact h1
  have hDtwo : wordPrefix (nextColumns d J) 2=[9,1] := by
    change [nextColumns d J 0,nextColumns d J 1]=[9,1]
    rw [hD0,hD1]
  have hoD := short_forward_nongrowing 9 [1] (by decide) (by decide)
    nine_one_growing_false d J hd (by change 2≤J; omega) hDtwo
  have hJK : J=K := by simpa only [nextWidth,hoD,if_true] using hwD
  have hDimage := (image_six d J K C (by omega) hmapD).trans hpC
  have hDtail := nongrowing_prefix d J 6 [9,1,1,14,3,10] hd (by omega) hoD hDimage
  have hpD := nine_one_one_low_nongrowing_source _ hDtail
  have hGrowing := actual_four_ten_ten_six_growing_source
    (t-2) J D (by omega) hD' hpD
  have hwidth : 11≤L := by have hj := hGrowing.1; omega
  exact ⟨hwidth,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD',hJK,hwD,hmapD,hoD,hpD,hDtail,hGrowing⟩

#print axioms actual_eighteen_two_three_low_incoming

end Actual196SourceNineE8LowFourthIncoming

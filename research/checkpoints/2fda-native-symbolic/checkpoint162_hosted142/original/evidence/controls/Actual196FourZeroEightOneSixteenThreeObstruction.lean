import Lean
import P196.Actual196FourteenSourceEighteenOneGrowingContinuation
import P196.Actual196TwelveTwelveLowFifthRestriction

/-!
Actual zero-prefix obstructions used by the surviving lower-bit ancestry.
The accepted one-zero-small obstruction, nongrowing inversion and growing
output bounds are reused on the same canonical predecessors.
-/
namespace Actual196FourZeroEightOneSixteenThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenOneGrowingContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "smallZeroAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

private theorem zero_port_double_lower
    (A z v : Nat) (hy : SevenColumn.carry A z=0)
    (he : v=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    2*A≤v := by
  have hAz : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A<10 := by omega
  have he' : v=A+(A+z) := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hAz] using he
  omega

private theorem even_zero_nongrowing_source
    (h v w : Nat) (hh1 : 1≤h) (hh17 : h≤17) (hh9 : h≠9)
    (hheven : h%2=0) (s : List Nat)
    (hn : NoOverflow [h,0,v,w] s 0 0) :
    ∃ C D, s=[h/2,0,C,D] ∧ 2*C≤v := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := nongrowing_uncons hn
  have hfirst : A=h/2 ∧ p=0 ∧ SevenColumn.carry A 0=0 := by
    have hbase := nongrowing_inverse_unique h A 0 0 p
      hh1 hh17 hh9 hA (by decide) hp hy0 he0
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,hheven] using hbase
  rw [hfirst.2.2,hfirst.2.1] at tail0
  obtain ⟨B,q,s2,hs1,_hB,_hq,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hsecond := (smallZeroAccepted% nongrowing_zero_zero) B q hy1 he1
  rw [hsecond.2.2,hsecond.2.1] at tail1
  obtain ⟨C,r,s3,hs2,_hC,_hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,z,_s4,hs3,_hD,_hz,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨C,D,?_,zero_port_double_lower C r v hy2 he2⟩
  rw [hs0,hs1,hs2,hs3,hfirst.1,hsecond.1]

private theorem actual_two_zero_small_impossible
    (t L v w : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,0,v,w]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [2,0,v,w] ha hK ho hip
    obtain ⟨C,D,hs,hC⟩ := even_zero_nongrowing_source 2 v w
      (by decide) (by decide) (by decide) (by decide) (wordPrefix q 4) hno
    change wordPrefix (columnSum u K) 4=[1,0,C,D] at hs
    exact actual_one_zero_small_impossible (t-1) K C D u (by omega) (by omega) hu hs
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have htail := (growing_four_frame 2 0 v w
      (by decide) (by decide) q K ha hK ho1 hip).2
    obtain ⟨A,z,_s1,_hs0,_hA,hz,hy,he,_tail1⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 2 1 0 A z (by decide) hz hy he
    omega

theorem actual_four_zero_width_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[4,0]) : False := by
  have h0 : columnSum d L 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [4,0,columnSum d L 2,columnSum d L 3] := by
    rw [prefix_four,h0,h1]
  have hv := (canonical_admissible _ _ _ hd).2.2.1 2 (by omega)
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4
      [4,0,columnSum d L 2,columnSum d L 3] ha hK ho hip
    obtain ⟨C,D,hs,hC⟩ := even_zero_nongrowing_source
      4 (columnSum d L 2) (columnSum d L 3)
      (by decide) (by decide) (by decide) (by decide) (wordPrefix q 4) hno
    change wordPrefix (columnSum u K) 4=[2,0,C,D] at hs
    exact actual_two_zero_small_impossible (t-1) K C D u (by omega) (by omega) hu hs
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have htail := (growing_four_frame 4 0 (columnSum d L 2) (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip).2
    obtain ⟨A,z,_s1,_hs0,_hA,hz,hy,he,_tail1⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 4 1 0 A z (by decide) hz hy he
    omega

private theorem eight_one_nongrowing_head
    (v w : Nat) (s : List Nat) (h : NoOverflow [8,1,v,w] s 0 0) :
    ∃ rest, s=4::0::rest := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hfirst : A=4 ∧ p=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 p
      (by decide) (by decide) (by decide) hA (by decide) hp hy0 he0
  rw [hfirst.2.2,hfirst.2.1] at tail0
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have hsecond : B=0 ∧ q=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 q
      (by decide) (by decide) (by decide) hB (by decide) hq hy1 he1
  refine ⟨s2,?_⟩
  rw [hs0,hs1,hfirst.1,hsecond.1]

theorem actual_eight_one_width_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[8,1]) : False := by
  have h0 : columnSum d L 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [8,1,columnSum d L 2,columnSum d L 3] := by
    rw [prefix_four,h0,h1]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4
      [8,1,columnSum d L 2,columnSum d L 3] ha hK ho hip
    obtain ⟨rest,hs⟩ := eight_one_nongrowing_head
      (columnSum d L 2) (columnSum d L 3) (wordPrefix q 4) hno
    have hp2 := congrArg (fun xs : List Nat => xs.take 2) hs
    change wordPrefix (columnSum u K) 2=[4,0] at hp2
    exact actual_four_zero_width_five_impossible (t-1) K u (by omega) hu hp2
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have htail := (growing_four_frame 8 1 (columnSum d L 2) (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip).2
    obtain ⟨A,z,_s1,_hs0,_hA,hz,hy,he,_tail1⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 8 1 1 A z (by decide) hz hy he
    omega

private theorem sixteen_three_nongrowing_head
    (v w : Nat) (s : List Nat) (h : NoOverflow [16,3,v,w] s 0 0) :
    ∃ rest, s=8::1::rest := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hfirst : A=8 ∧ p=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 p
      (by decide) (by decide) (by decide) hA (by decide) hp hy0 he0
  rw [hfirst.2.2,hfirst.2.1] at tail0
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have hsecond : B=1 ∧ q=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 q
      (by decide) (by decide) (by decide) hB (by decide) hq hy1 he1
  refine ⟨s2,?_⟩
  rw [hs0,hs1,hfirst.1,hsecond.1]

theorem actual_sixteen_three_width_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[16,3]) : False := by
  have h0 : columnSum d L 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [16,3,columnSum d L 2,columnSum d L 3] := by
    rw [prefix_four,h0,h1]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=16 at hh
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 4
    [16,3,columnSum d L 2,columnSum d L 3] ha hK ho hip
  obtain ⟨rest,hs⟩ := sixteen_three_nongrowing_head
    (columnSum d L 2) (columnSum d L 3) (wordPrefix q 4) hno
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hs
  change wordPrefix (columnSum u K) 2=[8,1] at hp2
  exact actual_eight_one_width_five_impossible (t-1) K u (by omega) hu hp2

end Actual196FourZeroEightOneSixteenThreeObstruction

#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_four_zero_width_five_impossible
#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_eight_one_width_five_impossible
#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_sixteen_three_width_five_impossible

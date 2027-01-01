import P196.Actual196HighFourthEighteenGenuineTwelveSixThirteen
import P196.Actual196FiveFourteenNineNineGrowingRestriction

namespace Actual196HighFourthEighteenGenuineNineBranch

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196HighFourthEighteenGenuineTwelveSixThirteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_one_ten_sixteen_small_false
    (U : Nat) (hU : U≤5) (s : List Nat)
    (h : OverflowTail [10,16,U] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hA18 : A=18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he0 hy1
    omega
  have ha1 : a=1 := by
    rw [hA18] at he0
    simp only [SevenColumn.lowDigit] at he0
    omega
  have hlow : SevenColumn.carry A 1=1 := by
    simpa only [hA18] using (show SevenColumn.carry 18 1=1 by decide)
  rw [hlow] at he1 tail1
  rw [ha1,hA18] at hy1
  rw [hA18] at he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 9 7 1 B b c
    (by decide) (by decide) (by decide) hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbnd := growing_output_bounds 7 b U C c hb hc hy2 he2
  omega

theorem actual_one_ten_sixteen_small_fourth_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,10,16,U]) : False := by
  exact (nineTwelveReturn% actual_one_four_dead)
    10 16 U (growing_one_ten_sixteen_small_false U hU) t L d hL hd hp

private theorem growing_small_second_false
    (A B C D : Nat) (hBA : B+1<A) (s : List Nat)
    (h : OverflowTail [B,C,D] s (A+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hbnd := growing_output_bounds A 1 B a z (by decide) hz hy he
  omega

private theorem actual_three_one_thirteen_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,1,13,4]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 1 13 4 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 3 [1,13,4]
        (by decide) (by decide) (growing_small_second_false 3 1 13 4 (by decide))
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=10 ∧ b=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 1 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=16 ∧ c=0 ∧ SevenColumn.carry C 1=1 := by
    simpa using nongrowing_inverse_unique 13 C 1 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=1 := by
    have hi := nongrowing_inverse_unique 4 D 1 0 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
    omega
  have hnil : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[1,10,16,1] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3]
  exact actual_one_ten_sixteen_small_fourth_impossible
    (t-1) L 1 e hL (by decide) he hep

private theorem actual_six_three_six_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,3,6,10]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 3 6 10 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 6 [3,6,10]
        (by decide) (by decide) (growing_small_second_false 6 3 6 10 (by decide))
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=13 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 6 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=4 := by
    have hi := nongrowing_inverse_unique 10 D 1 0 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
    omega
  have hnil : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[3,1,13,4] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3]
  exact actual_three_one_thirteen_four_impossible (t-1) L e hL he hep

theorem actual_twelve_six_thirteen_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,6,13,0]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 6 13 0 d hL hd hp (by
      intro q K ha _hK hip
      have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0=12 at hh
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=6 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=6 ∧ c=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 13 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := (kOneReturnAccepted% nongrowing_zero_reverse_one) D z hD hz hy3 he3
  have hnil : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[6,3,6,10] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]
  exact actual_six_three_six_ten_impossible (t-1) L e hL he hep

theorem actual_fourteen_eighteen_genuine_nine_predecessor
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] := by
  obtain ⟨ht,e,f,q,K,c,u,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hc,hu,hv,hcu,hqp⟩ :=
    actual_fourteen_eighteen_genuine_twelve_six_thirteen_predecessor
      t L p r d hL hpbit hrbit hd hp
  have hc1 : c=1 := by
    by_cases hc0 : c=0
    · have hbad : wordPrefix (columnSum q K) 4=[12,6,13,0] := by
        have hh := congrArg (fun xs : List Nat => xs.take 4) hqp
        simpa [hc0] using hh
      exact False.elim (actual_twelve_six_thirteen_zero_impossible
        (((t-1)-1)-1) K q (by omega) hq hbad)
    · omega
  have hu1 : u=1 := by omega
  have h5 : 1+2*p+9*u=10+2*p := by omega
  rw [hc1,h5] at hqp
  refine ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
    hep,hfp,hK6,hv,?_⟩
  simpa using hqp

end Actual196HighFourthEighteenGenuineNineBranch

#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_one_ten_sixteen_small_fourth_impossible
#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_twelve_six_thirteen_zero_impossible
#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_fourteen_eighteen_genuine_nine_predecessor

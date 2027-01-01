import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-!
An actual obstruction for the lower-fourth arm of the mixed-sixth ancestry.
The accepted inverse and zero-cell lemmas are reused. Each later obstruction
uses the SAME canonical predecessor and its complete forward map.
-/
namespace Actual196SixteenTwelveZeroThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_three_zero_zero_growing_false
    (s : List Nat) (h : OverflowTail [3,0,0] s 13 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨_B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hdigit : SevenColumn.lowDigit 13 u=3+u := by
    change (13+u)%10=3+u
    omega
  rw [hdigit] at he0
  have hu0 : u=0 := by omega
  have hAzero : SevenColumn.lowDigit A 1=0 := by omega
  rw [hu0] at hy1
  have hAvalue :=
    (kOneMainReturn% low_one_zero_reverse_zero) A v hA hv hy1 hAzero
  have hprevious : SevenColumn.lowDigit A v=9 := by
    rw [hAvalue.1,hAvalue.2.1]
    all_goals rfl
  rw [hprevious] at he1
  omega

private theorem four_three_zero_zero_nongrowing_false
    (s : List Nat) (h : NoOverflow [4,3,0,0] s 0 0) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,_hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_reverse_one) C c hC hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,_s4,_hs3,_hD,_hn,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  exact (kOneMainAccepted% nongrowing_zero_lower_one_impossible) D n hy3 he3

theorem actual_four_three_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,0,0]) : False := by
  obtain ⟨_e,_K,_he,_hKL,_hnext,_hmap,_hmode,hno⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 4 3 0 0 d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 4 [3,0,0] (by decide) (by decide)
          four_three_zero_zero_growing_false q K ha
          (by change 4≤K; exact hK) hip)
  exact four_three_zero_zero_nongrowing_false _ hno

private theorem eight_six_zero_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [8,6,0,1] s 0 0) :
    s=[4,3,0,0] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_zero) C c hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=0 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 1 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

theorem actual_eight_six_zero_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,6,0,1]) : False := by
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 8 6 0 1 d hL hd hp (by
        intro q K ha hK hip
        exact (kOneMainAccepted% forward_small_second_nongrowing)
          8 6 [0,1] (by decide) (by decide) (by decide) q K ha
          (by change 4≤K; exact hK) hip)
  have hs := eight_six_zero_one_nongrowing_source _ hno
  exact actual_four_three_zero_zero_impossible (t-1) K e (by omega) he hs

private theorem sixteen_twelve_zero_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,12,0,3] s 0 0) :
    s=[8,6,0,1] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_zero) C c hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=1 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 3 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

theorem actual_sixteen_twelve_zero_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,12,0,3]) : False := by
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 16 12 0 3 d hL hd hp (by
        intro q K ha _hK hip
        have hhead : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hs := sixteen_twelve_zero_three_nongrowing_source _ hno
  exact actual_eight_six_zero_one_impossible (t-1) K e (by omega) he hs

end Actual196SixteenTwelveZeroThreeObstruction

#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_four_three_zero_zero_impossible
#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_eight_six_zero_one_impossible
#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_sixteen_twelve_zero_three_impossible

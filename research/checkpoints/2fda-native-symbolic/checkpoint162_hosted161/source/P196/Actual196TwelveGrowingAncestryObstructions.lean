import P196.Actual196FiveFourteenNineNineGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

namespace Actual196TwelveGrowingAncestryObstructions

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_zero_lower_one_false
    (D z : Nat) (hy : SevenColumn.carry D z=0)
    (he : 0=SevenColumn.lowDigit D 1+SevenColumn.lowDigit D z) : False := by
  exact (kOneReturnAccepted% nongrowing_zero_lower_one_impossible) D z hy he

private theorem growing_three_three_eighteen_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [3,18,U] s 12 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_zero_balance 3 1 A a b
    (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbnd := growing_output_bounds 0 a 18 B b ha hb hy1 he1
  omega

private theorem actual_three_three_eighteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,3,18,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 3 18 U d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 3 [3,18,U]
        (by decide) (by decide) (growing_three_three_eighteen_false U)
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=11 := by
    have hi := nongrowing_inverse_unique 3 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
    omega
  rw [hs1,h0.1,h1] at hs0
  have he0' : columnSum e L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs0
  have he1' : columnSum e L 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs0
  have hep : wordPrefix (columnSum e L) 4=
      [1,11,columnSum e L 2,columnSum e L 3] := by
    rw [prefix_four,he0',he1']
  exact (kOneReturnAccepted% actual_one_large_second_impossible)
    (t-1) L 11 (columnSum e L 2) (columnSum e L 3) e
    hL (by decide) he hep

private theorem growing_six_seven_sixteen_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [7,16,U] s 15 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 6 1 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbnd := growing_output_bounds 1 a 16 B b ha hb hy1 he1
  omega

private theorem actual_six_seven_sixteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,7,16,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 7 16 U d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 6 [7,16,U]
        (by decide) (by decide) (growing_six_seven_sixteen_false U)
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 7 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  have h2 : C=18 := by
    have hi := nongrowing_inverse_unique 16 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    omega
  rw [hs1,hs2,h0.1,h1.1,h2] at hs0
  have he0' : columnSum e L 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs0
  have he1' : columnSum e L 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs0
  have he2' : columnSum e L 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hs0
  have hep : wordPrefix (columnSum e L) 4=
      [3,3,18,columnSum e L 3] := by
    rw [prefix_four,he0',he1',he2']
  exact actual_three_three_eighteen_impossible
    (t-1) L (columnSum e L 3) e hL he hep

theorem actual_twelve_fifteen_thirteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,15,13,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 15 13 U d hL hd hp (by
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
  have h1 : B=7 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 15 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  have h2 : C=16 := by
    have hi := nongrowing_inverse_unique 13 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    omega
  rw [hs1,hs2,h0.1,h1.1,h2] at hs0
  have he0' : columnSum e L 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs0
  have he1' : columnSum e L 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs0
  have he2' : columnSum e L 2=16 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hs0
  have hep : wordPrefix (columnSum e L) 4=
      [6,7,16,columnSum e L 3] := by
    rw [prefix_four,he0',he1',he2']
  exact actual_six_seven_sixteen_impossible
    (t-1) L (columnSum e L 3) e hL he hep

private theorem growing_six_three_two_zero_false
    (s : List Nat) (h : OverflowTail [3,2,0] s 15 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,_hA,ha,hy0,he0,_tail0⟩ := overflow_uncons h
  have hbnd := growing_output_bounds 6 1 3 A a (by decide) ha hy0 he0
  omega

private theorem actual_six_three_two_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,3,2,0]) : False := by
  obtain ⟨_e,_K,_he,_hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 3 2 0 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 6 [3,2,0]
        (by decide) (by decide) growing_six_three_two_zero_false
        q K ha (by change 4≤K; exact hK) hip)
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=11 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 2 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,_s4,_hs3,_hD,_hz,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  exact nongrowing_zero_lower_one_false D z hy3 he3

theorem actual_twelve_six_four_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,6,4,0]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 6 4 0 d hL hd hp (by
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
  have h2 : C=2 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 4 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,_hD,_hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := (kOneReturnAccepted% nongrowing_zero_zero) D z hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[6,3,2,0] := by
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]
  exact actual_six_three_two_zero_impossible (t-1) L e hL he hep

theorem actual_twelve_fifteen_four_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,15,4,0]) : False := by
  obtain ⟨_e,_K,_he,_hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 15 4 0 d hL hd hp (by
      intro q K ha _hK hip
      have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0=12 at hh
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=6 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=7 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 15 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=12 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 4 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,_s4,_hs3,_hD,_hz,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  exact nongrowing_zero_lower_one_false D z hy3 he3

end Actual196TwelveGrowingAncestryObstructions

#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_thirteen_impossible
#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_six_four_zero_impossible
#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_four_zero_impossible

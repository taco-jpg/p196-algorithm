import P196.Actual196FiveFourteenNineNineGrowingRestriction

/-!
Connected actual obstruction for the small fifth cell of [3,9,10,9,A].
The accepted growing balances and nongrowing inverse identities are reused.
Both source-nine alternatives remain until the SAME actual predecessors
supply their contradictions; no finite inverse graph is generated.
-/
namespace Actual196ThreeNineTenNineSmallFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_three_nine_ten_nine_small_false
    (U : Nat) (hU : U≤2) (s : List Nat)
    (h : OverflowTail [9,10,9,U] s 12 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,s3,_hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 6 4 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2 tail2
  rw [h1.1] at hy2 he2
  obtain ⟨D,d,_s4,_hs3,_hD,hd,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 4 5 b C c d
    (by decide) (by decide) hb hC hc hd hy2 he2 hy3
  rw [h2.2] at he3
  rw [h2.1] at hy3 he3
  have hbnd := growing_output_bounds 5 c U D d hc hd hy3 he3
  omega

private theorem growing_one_nine_fifteen_low_fourth_false
    (U : Nat) (hU : U≤5) (s : List Nat)
    (h : OverflowTail [9,15,U] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 8 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 8 7 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbnd := growing_output_bounds 7 b U C c hb hc hy2 he2
  omega

private theorem growing_one_nine_fifteen_nine_zero_false
    (s : List Nat) (h : OverflowTail [9,15,9,0] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 8 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,s3,_hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 8 7 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2 tail2
  rw [h1.1] at hy2 he2
  obtain ⟨D,d,_s4,_hs3,_hD,hd,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 7 2 b C c d
    (by decide) (by decide) hb hC hc hd hy2 he2 hy3
  rw [h2.2] at he3
  rw [h2.1] at hy3 he3
  have hbnd := growing_output_bounds 2 c 0 D d hc hd hy3 he3
  omega

private theorem actual_one_nine_fifteen_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,15,9,0]) : False := by
  obtain ⟨e,K,he,_hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_five_relation)
      t L 1 9 15 9 0 d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 1 [9,15,9,0]
          (by decide) (by decide) growing_one_nine_fifteen_nine_zero_false
          q K ha (by change 5≤K; exact hK) hip)
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,_tail0⟩ := nongrowing_uncons hno
  have h0 : A=0 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 1 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  have hhead : columnSum e K 0=0 := by
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hs0
    change columnSum e K 0=A at hh
    exact hh.trans h0.1
  have hpositive := (canonical_admissible _ _ _ he).2.1
  rw [hhead] at hpositive
  omega

private theorem nongrowing_three_nine_ten_nine_small_source
    (U : Nat) (hU : U≤2) (s : List Nat)
    (h : NoOverflow [3,9,10,9,U] s 0 0) :
    (∃ r, s=1::9::15::4::r) ∨
    s=[1,9,15,9,0] ∨ (∃ r, s=1::14::r) := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1
  rcases h1 with ⟨hB9,hb1,hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=15 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 10 C 0 1 c
        (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,s4,hs3,_hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hDn : D+n<10 := by
      change (D+n)/10=0 at hy3
      omega
    by_cases hD9 : D=9
    · have hn0 : n=0 := by omega
      have hDlow : SevenColumn.carry D 1=1 := by
        rw [hD9]
        decide +kernel
      rw [hDlow,hn0] at tail3
      obtain ⟨E,m,s5,hs4,_hE,_hm,hy4,he4,tail4⟩ := nongrowing_uncons tail3
      have hEm : E+m<10 := by
        change (E+m)/10=0 at hy4
        omega
      have hE0 : E=0 := by
        by_cases hE9 : E=9
        · have hm0 : m=0 := by omega
          rw [hE9,hm0] at he4
          change U=9 at he4
          omega
        · have hE1 : E+1<10 := by omega
          have hl1 : SevenColumn.lowDigit E 1=E+1 :=
            Nat.mod_eq_of_lt hE1
          have hlm : SevenColumn.lowDigit E m=E+m :=
            Nat.mod_eq_of_lt hEm
          rw [hl1,hlm] at he4
          omega
      have hs5 : s5=[] := by cases tail4 <;> rfl
      rw [hs1,hs2,hs3,hs4,hs5,h0.1,hB9,h2.1,hD9,hE0] at hs0
      exact Or.inr (Or.inl hs0)
    · have hD1 : D+1<10 := by omega
      have hl1 : SevenColumn.lowDigit D 1=D+1 :=
        Nat.mod_eq_of_lt hD1
      have hln : SevenColumn.lowDigit D n=D+n :=
        Nat.mod_eq_of_lt hDn
      rw [hl1,hln] at he3
      have hD4 : D=4 := by omega
      rw [hs1,hs2,hs3,h0.1,hB9,h2.1,hD4] at hs0
      exact Or.inl ⟨s4,hs0⟩
  · rw [hs1,h0.1,hB14] at hs0
    exact Or.inr (Or.inr ⟨s2,hs0⟩)

theorem actual_three_nine_ten_nine_small_fifth_impossible
    (t L A : Nat) (d : Nat → Nat) (hL : 6≤L) (hA : A≤2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,9,10,9,A]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_five_relation)
      t L 3 9 10 9 A d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 3 [9,10,9,A]
          (by decide) (by decide) (growing_three_nine_ten_nine_small_false A hA)
          q K ha (by change 5≤K; exact hK) hip)
  subst K
  rcases nongrowing_three_nine_ten_nine_small_source A hA _ hno with
    ⟨r,hsmall⟩ | hzero | ⟨r,hlarge⟩
  · have hfour := congrArg (fun xs : List Nat => xs.take 4) hsmall
    change wordPrefix (columnSum e L) 4=[1,9,15,4] at hfour
    exact (nineTwelveReturn% actual_one_four_dead)
      9 15 4 (growing_one_nine_fifteen_low_fourth_false 4 (by decide))
      (t-1) L e (by omega) he hfour
  · exact actual_one_nine_fifteen_nine_zero_impossible (t-1) L e hL he hzero
  · have h0 : columnSum e L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hlarge
    have h1 : columnSum e L 1=14 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hlarge
    have hfour : wordPrefix (columnSum e L) 4=
        [1,14,columnSum e L 2,columnSum e L 3] := by
      rw [prefix_four,h0,h1]
    exact (kOneReturnAccepted% actual_one_large_second_impossible)
      (t-1) L 14 (columnSum e L 2) (columnSum e L 3) e
      (by omega) (by decide) he hfour

end Actual196ThreeNineTenNineSmallFifthObstruction

#print axioms Actual196ThreeNineTenNineSmallFifthObstruction.actual_three_nine_ten_nine_small_fifth_impossible

import Lean
import P196.Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion

/-! SOURCE_ONLY_UNCOMPILED.
New actual-row upper cuts following the same [3,9,10,7] growing history.
The imported parent is pending source, not a newly accepted provider.
No inverse graph, finite orbit certificate, or native execution is used.
-/
namespace Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Actual196FourteenSourceNineReturnSlice
  (actual_width_five_three growing_actual_interior_balance)
open _root_.Actual196BSecondNongrowingRootOneLowFifthZeroBranch
  (forward_head_gt_ten_nongrowing)
open _root_.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
  (actual_three_fourteen_impossible seven_nine_zero_forward_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "reuse1418113Parent[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion
  let space := `Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuse1418113Base[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth
  let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuse1418113Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem actual_three_nine_ten_seven_nine_sixth_bound
    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[3,9,10,7,9,v]) : v≤16 := by
  have d0 : columnSum d n 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=7 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have d5 : columnSum d n 5=v :=
    congrArg (fun xs : List Nat => xs.getD 5 0) head
  by_cases six : n=6
  · have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
    have reflected := adD.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,d0,d5] at reflected
    omega
  · have room7 : 7≤n := by omega
    have head4 : wordPrefix (columnSum d n) 4=[3,9,10,7] := by
      change [columnSum d n 0,columnSum d n 1,columnSum d n 2,columnSum d n 3]=_
      rw [d0,d1,d2,d3]
    obtain ⟨e,K,canE,ad,width,_next,maps,one⟩ :=
      reuse1418113Parent[actual_three_nine_ten_seven_growing_previous]
        t n d room can head4
    let q := columnSum e K
    have out0 : nextColumns q K 0=3 :=
      (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
    have out1 : nextColumns q K 1=9 :=
      (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
    have out2 : nextColumns q K 2=10 :=
      (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
    have out3 : nextColumns q K 3=7 :=
      (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
    have out4 : nextColumns q K 4=9 :=
      (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
    have out5 : nextColumns q K 5=v :=
      (maps 5 (by omega)).trans d5
    obtain ⟨q3,low4⟩ := reuse1418113Parent[three_nine_ten_seven_growing_frame]
      q K ad (by omega) one out0 out1 out2 out3
    have bit3 := carry_bounded q K ad.2.2.1 (K-3) (by omega)
    obtain ⟨q4,low5⟩ := growing_actual_interior_balance
      q K 4 3 6 (carry q (K-3)) ad
      (by decide) (by omega) one (by decide) (by decide) (by omega)
      q3 low4 (by rw [show K-4+1=K-3 by omega]) out4
    have bit4 := carry_bounded q K ad.2.2.1 (K-4) (by omega)
    have upper := reuse1418113Base[following_upper]
      q K 5 6 (carry q (K-4)) ad
      (by decide) (by omega) one (by omega) q4 low5
      (by rw [show K-5+1=K-4 by omega])
    rw [out5] at upper
    exact upper

private theorem seven_nine_zero_sixteen_previous
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[7,9,0,16]) :
    ∃ e, Canonical (orbit 196 (t-1)) e n ∧
      Admissible n (columnSum e n) ∧
      nextWidth (columnSum e n) n=n ∧
      (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
      carry (columnSum e n) n=0 ∧
      wordPrefix (columnSum e n) 4=[3,9,10,7] ∧
      carry (columnSum e n) 4=0 ∧ carry (columnSum e n) (n-4)=1 := by
  obtain ⟨e,K,canE,ad,next,maps,upper⟩ :=
    reuse1418113Base[previous_context] t n d (by omega) can
  let q := columnSum e K
  have out0 : nextColumns q K 0=7 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have out1 : nextColumns q K 1=9 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have out2 : nextColumns q K 2=0 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have out3 : nextColumns q K 3=16 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have zero := seven_nine_zero_forward_nongrowing q K ad (by omega) out0 out1 out2
  change nextWidth q K=n at next
  have width : K=n := by simpa [nextWidth,zero] using next
  subst K
  obtain ⟨value0,far1raw,low1⟩ :=
    reuse1418113Base[ng_step] q n 0 0 0 7 ad (by omega) zero
      rfl zero out0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=3 := by omega
  have far1 : carry q (n-1)=1 := by simpa using far1raw
  have cell1 := reuse1418113Ten[ng_cell] q n 1 0 1 9 ad
    (by omega) zero low1 far1 out1
  obtain ⟨far2,choices⟩ := reuse1418113Ten[ng_zero_one_nine]
    (q 1) (carry q 2) (carry q (n-2)) cell1
  rcases choices with ⟨q1,low2⟩ | ⟨q1,low2⟩
  · have cell2 := reuse1418113Ten[ng_cell] q n 2 0 1 0 ad
      (by omega) zero low2 far2 out2
    obtain ⟨q2,low3,far3⟩ := reuse1418113Ten[ng_zero_one_zero]
      (q 2) (carry q 3) (carry q (n-3)) cell2
    obtain ⟨value3,far4raw,low4⟩ :=
      reuse1418113Base[ng_step] q n 3 1 0 16 ad (by omega) zero
        low3 far3 out3 (by decide) (by decide) (by decide) (by decide)
    have q3 : q 3=7 := by omega
    have far4 : carry q (n-4)=1 := by simpa using far4raw
    have prefix4 : wordPrefix q 4=[3,9,10,7] := by
      change [q 0,q 1,q 2,q 3]=_
      rw [q0,q1,q2,q3]
    exact ⟨e,canE,ad,next,maps,zero,prefix4,low4,far4⟩
  · have prefix2 : wordPrefix q 2=[3,14] := by
      change [q 0,q 1]=_
      rw [q0,q1]
    have clock := actual_width_five_three (t-1) n e (by omega) canE
    exact (actual_three_fourteen_impossible
      (t-1) n e (by omega) (by omega) canE prefix2).elim

private theorem actual_seven_nine_zero_sixteen_fifth_bound
    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[7,9,0,16,v]) : v≤9 := by
  have head4 : wordPrefix (columnSum d n) 4=[7,9,0,16] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) head
    simpa using h
  obtain ⟨e,canE,ad,_next,maps,zero,prefix4,low4,far4⟩ :=
    seven_nine_zero_sixteen_previous t n d room can head4
  let q := columnSum e n
  have q0 : q 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix4
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix4
  have q2 : q 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix4
  have q3 : q 3=7 := congrArg (fun xs : List Nat => xs.getD 3 0) prefix4
  have prefix5 : wordPrefix q 5=[3,9,10,7,q 4] := by
    change [q 0,q 1,q 2,q 3,q 4]=_
    rw [q0,q1,q2,q3]
  have upper : q 4≤13 :=
    reuse1418113Parent[actual_three_nine_ten_seven_fifth_bound]
      (t-1) n (q 4) e room canE prefix5
  have out4 : nextColumns q n 4=v :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have cell4 := reuse1418113Ten[ng_cell] q n 4 0 1 v ad
    (by omega) zero low4 far4 out4
  rcases cell4 with ⟨bound4,lowbit,farbit,lowEq,farEq,balance⟩
  omega

private theorem actual_seven_nine_zero_sixteen_nine_sixth_bound
    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[7,9,0,16,9,v]) : v≤13 := by
  have head4 : wordPrefix (columnSum d n) 4=[7,9,0,16] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) head
    simpa using h
  obtain ⟨e,canE,ad,_next,maps,zero,prefix4,low4,far4⟩ :=
    seven_nine_zero_sixteen_previous t n d room can head4
  let q := columnSum e n
  have q0 : q 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix4
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix4
  have q2 : q 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix4
  have q3 : q 3=7 := congrArg (fun xs : List Nat => xs.getD 3 0) prefix4
  have prefix5 : wordPrefix q 5=[3,9,10,7,q 4] := by
    change [q 0,q 1,q 2,q 3,q 4]=_
    rw [q0,q1,q2,q3]
  have upper4 : q 4≤13 :=
    reuse1418113Parent[actual_three_nine_ten_seven_fifth_bound]
      (t-1) n (q 4) e room canE prefix5
  have out4 : nextColumns q n 4=9 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have cell4 := reuse1418113Ten[ng_cell] q n 4 0 1 9 ad
    (by omega) zero low4 far4 out4
  rcases cell4 with ⟨bound4,lowbit,farbit,lowEq,farEq,balance⟩
  have q4 : q 4=9 := by omega
  have low5 : carry q 5=0 := by omega
  have far5 : carry q (n-5)=1 := by omega
  have prefix6 : wordPrefix q 6=[3,9,10,7,9,q 5] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [q0,q1,q2,q3,q4]
  have upper5 : q 5≤16 :=
    actual_three_nine_ten_seven_nine_sixth_bound (t-1) n (q 5) e room canE prefix6
  have out5 : nextColumns q n 5=v :=
    (maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)
  have cell5 := reuse1418113Ten[ng_cell] q n 5 0 1 v ad
    (by omega) zero low5 far5 out5
  rcases cell5 with ⟨bound5,lowbit6,farbit6,lowEq5,farEq5,balance5⟩
  omega

private theorem fourteen_eighteen_one_previous
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[14,18,1]) :
    ∃ e, Canonical (orbit 196 (t-1)) e n ∧
      Admissible n (columnSum e n) ∧
      nextWidth (columnSum e n) n=n ∧
      (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
      carry (columnSum e n) n=0 ∧
      wordPrefix (columnSum e n) 3=[7,9,0] ∧
      carry (columnSum e n) 3=0 ∧ carry (columnSum e n) (n-3)=1 := by
  obtain ⟨e,K,canE,ad,next,maps,upper⟩ :=
    reuse1418113Base[previous_context] t n d (by omega) can
  let q := columnSum e K
  have out0 : nextColumns q K 0=14 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have out1 : nextColumns q K 1=18 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have out2 : nextColumns q K 2=1 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have zero := forward_head_gt_ten_nongrowing q K ad (by rw [out0]; decide)
  change nextWidth q K=n at next
  have width : K=n := by simpa [nextWidth,zero] using next
  subst K
  obtain ⟨value0,far1raw,low1⟩ :=
    reuse1418113Base[ng_step] q n 0 0 0 14 ad (by omega) zero
      rfl zero out0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=7 := by omega
  have far1 : carry q (n-1)=0 := by simpa using far1raw
  have cell1 := reuse1418113Ten[ng_cell] q n 1 0 0 18 ad
    (by omega) zero low1 far1 out1
  obtain ⟨q1,low2,far2⟩ := reuse1418113Ten[ng_zero_zero_eighteen]
    (q 1) (carry q 2) (carry q (n-2)) cell1
  obtain ⟨value2,far3raw,low3⟩ :=
    reuse1418113Base[ng_step] q n 2 0 0 1 ad (by omega) zero
      low2 far2 out2 (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=0 := by omega
  have far3 : carry q (n-3)=1 := by simpa using far3raw
  have prefix3 : wordPrefix q 3=[7,9,0] := by
    change [q 0,q 1,q 2]=_
    rw [q0,q1,q2]
  exact ⟨e,canE,ad,next,maps,zero,prefix3,low3,far3⟩

/-- The [14,18,1,13] actual row has fifth column zero. -/
theorem actual_fourteen_eighteen_one_thirteen_fifth_zero
    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[14,18,1,13,v]) : v=0 := by
  have head3 : wordPrefix (columnSum d n) 3=[14,18,1] := by
    have h := congrArg (fun xs : List Nat => xs.take 3) head
    simpa using h
  obtain ⟨e,canE,ad,_next,maps,zero,prefix3,low3,far3⟩ :=
    fourteen_eighteen_one_previous t n d room can head3
  let q := columnSum e n
  have q0 : q 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix3
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix3
  have q2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix3
  have out3 : nextColumns q n 3=13 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  obtain ⟨value3,far4raw,low4⟩ :=
    reuse1418113Base[ng_step] q n 3 0 1 13 ad (by omega) zero
      low3 far3 out3 (by decide) (by decide) (by decide) (by decide)
  have q3 : q 3=16 := by omega
  have far4 : carry q (n-4)=1 := by simpa using far4raw
  have prefix5 : wordPrefix q 5=[7,9,0,16,q 4] := by
    change [q 0,q 1,q 2,q 3,q 4]=_
    rw [q0,q1,q2,q3]
  have upper4 : q 4≤9 :=
    actual_seven_nine_zero_sixteen_fifth_bound (t-1) n (q 4) e room canE prefix5
  have out4 : nextColumns q n 4=v :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have cell4 := reuse1418113Ten[ng_cell] q n 4 1 1 v ad
    (by omega) zero low4 far4 out4
  rcases cell4 with ⟨bound4,lowbit,farbit,lowEq,farEq,balance⟩
  omega

/-- With fifth zero, both proposed fourth-column bits force sixth at most eight. -/
theorem actual_fourteen_eighteen_one_zero_fifth_sixth_bound
    (t n k v : Nat) (d : Nat → Nat) (room : 6≤n) (kbit : k<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,v]) : v≤8 := by
  have head3 : wordPrefix (columnSum d n) 3=[14,18,1] := by
    have h := congrArg (fun xs : List Nat => xs.take 3) head
    simpa using h
  obtain ⟨e,canE,ad,_next,maps,zero,prefix3,low3,far3⟩ :=
    fourteen_eighteen_one_previous t n d room can head3
  let q := columnSum e n
  have q0 : q 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix3
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix3
  have q2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix3
  have out3 : nextColumns q n 3=4+9*k :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have out4 : nextColumns q n 4=0 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have out5 : nextColumns q n 5=v :=
    (maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)
  rcases (show k=0 ∨ k=1 by omega) with k0 | k1
  · have out3' : nextColumns q n 3=4 := by simpa [k0] using out3
    obtain ⟨_value3,far4raw,low4⟩ :=
      reuse1418113Base[ng_step] q n 3 0 1 4 ad (by omega) zero
        low3 far3 out3' (by decide) (by decide) (by decide) (by decide)
    have far4 : carry q (n-4)=0 := by simpa using far4raw
    have cell4 := reuse1418113Ten[ng_cell] q n 4 1 0 0 ad
      (by omega) zero low4 far4 out4
    rcases cell4 with ⟨bound4,lowbit,farbit,lowEq,farEq,balance⟩
    omega
  · have out3' : nextColumns q n 3=13 := by simpa [k1] using out3
    obtain ⟨value3,far4raw,low4⟩ :=
      reuse1418113Base[ng_step] q n 3 0 1 13 ad (by omega) zero
        low3 far3 out3' (by decide) (by decide) (by decide) (by decide)
    have q3 : q 3=16 := by omega
    have far4 : carry q (n-4)=1 := by simpa using far4raw
    have cell4 := reuse1418113Ten[ng_cell] q n 4 1 1 0 ad
      (by omega) zero low4 far4 out4
    obtain ⟨q4,low5,far5⟩ := reuse1418113Ten[ng_one_one_zero]
      (q 4) (carry q 5) (carry q (n-5)) cell4
    have prefix6 : wordPrefix q 6=[7,9,0,16,9,q 5] := by
      change [q 0,q 1,q 2,q 3,q 4,q 5]=_
      rw [q0,q1,q2,q3,q4]
    have upper5 : q 5≤13 :=
      actual_seven_nine_zero_sixteen_nine_sixth_bound
        (t-1) n (q 5) e room canE prefix6
    have cell5 := reuse1418113Ten[ng_cell] q n 5 1 1 v ad
      (by omega) zero low5 far5 out5
    rcases cell5 with ⟨bound5,lowbit6,farbit6,lowEq5,farEq5,balance5⟩
    omega

end Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts

import Lean
import P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth
import P196.Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts

/-! SOURCE_ONLY_UNCOMPILED.
A SAME actual growing history for the two high sixth values of [5,14,10,5,4].
The new upper cuts remove only the third-one source family. Both surviving
sixth-nine/eighteen source alternatives retain their correlated carries.
-/
namespace Direct196Overflow.BFiveFourteenTenFiveFourHighSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance growing_actual_equal_balance)
open _root_.Direct196Overflow.BFiveFourteenTenFiveFourSixth
  (actual_two_seventeen_four_twelve_eleven_impossible
   actual_five_fourteen_ten_five_four_sixth_le_ten)
open _root_.Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts
  (actual_fourteen_eighteen_one_thirteen_fifth_zero
   actual_fourteen_eighteen_one_zero_fifth_sixth_bound)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "reuse514HighBase[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth
  let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuse514HighTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuse514HighPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth
  let space := `Direct196Overflow.BFiveFourteenTenFiveFourSixth
  return ⟨(Lean.mkIdent
    (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem high_sixth_cell
    (x b z r v : Nat) (bound : x≤18)
    (bbit : b<2) (zbit : z<2) (rbit : r<2) (bz : b≤z)
    (reverse : z=(x+r)/10)
    (emitted : v=(x+b)%10+(9*b+z)%10)
    (lower : 9≤v) (upper : v≤10) :
    ∃ c, c<2 ∧ x=9+9*c ∧ b≤c ∧ c≤z ∧
      (x+b)/10=c ∧ v=9+(1-c)*z ∧ (c=0 → r=z) := by
  have choices : x=9 ∨ x=18 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
      rcases (show z=0 ∨ z=1 by omega) with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceMod] at emitted reverse <;> omega
  rcases choices with x9 | x18
  · have b0 : b=0 := by
      rcases (show b=0 ∨ b=1 by omega) with b0 | b1
      · exact b0
      · have z1 : z=1 := by omega
        simp only [x9,b1,z1,Nat.reduceAdd,Nat.reduceMod,Nat.mul_one] at emitted
        omega
    have rz : r=z := by rw [x9] at reverse; omega
    refine ⟨0,by decide,by omega,by omega,by omega,?_,?_,?_⟩
    · simp [x9,b0]
    · simp only [x9,b0,Nat.add_zero,Nat.mul_zero,Nat.zero_add,
        Nat.reduceMod,Nat.sub_zero,Nat.one_mul] at emitted ⊢
      have small : z<10 := by omega
      rw [Nat.mod_eq_of_lt small] at emitted
      exact emitted
    · intro _zero
      exact rz
  · have z1 : z=1 := by rw [x18] at reverse; omega
    have v9 : v=9 := by
      rcases (show b=0 ∨ b=1 by omega) with b0 | b1
      · simpa [x18,b0,z1] using emitted
      · simpa [x18,b1,z1] using emitted
    refine ⟨1,by decide,by omega,by omega,by omega,?_,?_,?_⟩
    · rw [x18]
      omega
    · simp [v9]
    · intro impossible
      omega

private theorem previous_growing
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[5,14,10,5,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ 6≤K ∧ K+1=n ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=1 := by
  have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d1 : columnSum d n 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d4 : columnSum d n 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have room7 : 7≤n := by
    by_cases six : n=6
    · have reflected := adD.2.2.2.1 1 (by omega)
      rw [show n-1-1=4 by omega,d1,d4] at reflected
      omega
    · omega
  obtain ⟨e,K,canE,ad,next,maps,upper⟩ :=
    reuse514HighBase[previous_context] t n d (by omega) can
  let q := columnSum e K
  have out0 : nextColumns q K 0=5 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have out1 : nextColumns q K 1=14 :=
    (maps 1 (by omega)).trans d1
  have out2 : nextColumns q K 2=10 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have out3 : nextColumns q K 3=5 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have out4 : nextColumns q K 4=4 := (maps 4 (by omega)).trans d4
  by_cases zero : carry q K=0
  · change nextWidth q K=n at next
    have width : K=n := by simpa [nextWidth,zero] using next
    subst K
    obtain ⟨value0,far1raw,low1⟩ :=
      reuse514HighBase[ng_step] q n 0 0 0 5 ad (by omega) zero
        rfl zero out0 (by decide) (by decide) (by decide) (by decide)
    have q0 : q 0=2 := by omega
    have far1 : carry q (n-1)=1 := by simpa using far1raw
    obtain ⟨value1,far2raw,low2⟩ :=
      reuse514HighBase[ng_step] q n 1 0 1 14 ad (by omega) zero
        low1 far1 out1 (by decide) (by decide) (by decide) (by decide)
    have q1 : q 1=17 := by omega
    have far2 : carry q (n-2)=0 := by simpa using far2raw
    obtain ⟨value2,far3raw,low3⟩ :=
      reuse514HighBase[ng_step] q n 2 1 0 10 ad (by omega) zero
        low2 far2 out2 (by decide) (by decide) (by decide) (by decide)
    have q2 : q 2=4 := by omega
    have far3 : carry q (n-3)=1 := by simpa using far3raw
    obtain ⟨value3,far4raw,low4⟩ :=
      reuse514HighBase[ng_step] q n 3 0 1 5 ad (by omega) zero
        low3 far3 out3 (by decide) (by decide) (by decide) (by decide)
    have q3 : q 3=12 := by omega
    have far4 : carry q (n-4)=1 := by simpa using far4raw
    obtain ⟨value4,_far5,low5⟩ :=
      reuse514HighBase[ng_step] q n 4 1 1 4 ad (by omega) zero
        low4 far4 out4 (by decide) (by decide) (by decide) (by decide)
    have q4 : q 4=11 := by omega
    have prefix5 : wordPrefix q 5=[2,17,4,12,11] := by
      change [q 0,q 1,q 2,q 3,q 4]=_
      rw [q0,q1,q2,q3,q4]
    exact (actual_two_seventeen_four_twelve_eleven_impossible
      (t-1) n e room canE prefix5).elim
  · have topbit := carry_bounded q K ad.2.2.1 K (by omega)
    have one : carry q K=1 := by omega
    change nextWidth q K=n at next
    have width : K+1=n := by simpa [nextWidth,one] using next
    exact ⟨e,K,canE,ad,by omega,width,next,maps,one⟩

theorem actual_five_fourteen_ten_five_four_high_sixth_history
    (t n v : Nat) (d : Nat → Nat) (room : 6≤n) (high : 9≤v)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,14,10,5,4,v]) :
    v≤10 ∧ ∃ e K a b c z r,
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      6≤K ∧ K+1=n ∧ nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=1 ∧
      a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧ r<2 ∧ b≤a ∧ b≤c ∧ c≤z ∧
      wordPrefix (columnSum e K) 6=[14,18,10,4+9*a,9*b,9+9*c] ∧
      v=9+(1-c)*z ∧ (c=0 → r=z) ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) 2=1 ∧
      carry (columnSum e K) 3=1 ∧ carry (columnSum e K) 4=a ∧
      carry (columnSum e K) 5=b ∧ carry (columnSum e K) 6=c ∧
      carry (columnSum e K) (K-1)=1 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) (K-3)=a ∧ carry (columnSum e K) (K-4)=b ∧
      carry (columnSum e K) (K-5)=z ∧ carry (columnSum e K) (K-6)=r := by
  have head5 : wordPrefix (columnSum d n) 5=[5,14,10,5,4] := by
    have h := congrArg (fun xs : List Nat => xs.take 5) head
    simpa using h
  have d5 : columnSum d n 5=v :=
    congrArg (fun xs : List Nat => xs.getD 5 0) head
  have upper := actual_five_fourteen_ten_five_four_sixth_le_ten
    t n d room can head5
  rw [d5] at upper
  obtain ⟨e,K,canE,ad,roomK,width,next,maps,one⟩ :=
    previous_growing t n d room can head5
  let q := columnSum e K
  have out0 : nextColumns q K 0=5 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have out1 : nextColumns q K 1=14 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have out2 : nextColumns q K 2=10 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have out3 : nextColumns q K 3=5 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have out4 : nextColumns q K 4=4 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have out5 : nextColumns q K 5=v := (maps 5 (by omega)).trans d5
  obtain ⟨q0,low1⟩ := reuse514HighBase[growing_first] q K 5 ad (by omega)
    (by decide) (by decide) one out0
  have bit1 := carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have bit2 := carry_bounded q K ad.2.2.1 (K-2) (by omega)
  have emitted1 := reuse514HighTen[growing_emission] q K 1 ad
    (by decide) (by omega) one
  rw [out1,low1,q0] at emitted1
  have reverse1 := (folded_carry_transition q K 1
    (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega] at reverse1
  obtain ⟨q1,far1,low2value⟩ := reuse514HighPrevious[first_two_growing_columns]
    (q 1) (carry q (K-1)) (carry q (K-2))
    (ad.2.2.1 1 (by omega)) (by omega) (by omega) reverse1 emitted1
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [low1]
    exact low2value
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 9 1 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q1) low2
    (by rw [show K-2+1=K-1 by omega]; exact far1) out2
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance
    q K 3 1 4 (carry q (K-2)) ad
    (by decide) (by omega) one (by decide) (by decide) (by omega)
    q2 low3 (by rw [show K-3+1=K-2 by omega]) out3
  have bit3 := carry_bounded q K ad.2.2.1 (K-3) (by omega)
  obtain ⟨q4,low5,far4le⟩ := growing_actual_equal_balance
    q K 4 4 (carry q (K-3)) ad (by decide) (by omega) one (by omega)
    q3 low4 (by rw [show K-4+1=K-3 by omega]) out4
  have bit4 := carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have bit5 := carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have bit6 := carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have bound5 : q 5≤18 := ad.2.2.1 5 (by omega)
  have emitted5 := reuse514HighTen[growing_emission] q K 5 ad
    (by decide) (by omega) one
  rw [out5,low5,q4] at emitted5
  have reverse4 := (folded_carry_transition q K 4
    (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,q4] at reverse4
  have far45 : carry q (K-4)≤carry q (K-5) := by omega
  have reverse5 := (folded_carry_transition q K 5
    (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at reverse5
  have far2 : carry q (K-2)=1 := by
    by_cases f20 : carry q (K-2)=0
    · by_cases f40 : carry q (K-4)=0
      · have prefix6 : wordPrefix q 6=[14,18,1,4+9*carry q (K-3),0,q 5] := by
          change [q 0,q 1,q 2,q 3,q 4,q 5]=_
          simp [q0,q1,q2,q3,q4,f20,f40]
        have small5 : q 5≤8 :=
          actual_fourteen_eighteen_one_zero_fifth_sixth_bound
            (t-1) K (carry q (K-3)) (q 5) e roomK (by omega) canE prefix6
        have f50 : carry q (K-5)=0 := by omega
        have digit : q 5%10=q 5 := Nat.mod_eq_of_lt (by omega)
        simp only [f40,f50,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
          Nat.zero_mod,digit] at emitted5
        omega
      · have f41 : carry q (K-4)=1 := by omega
        have f31 : carry q (K-3)=1 := by omega
        have prefix5 : wordPrefix q 5=[14,18,1,13,9] := by
          change [q 0,q 1,q 2,q 3,q 4]=_
          simp [q0,q1,q2,q3,q4,f20,f31,f41]
        have impossible := actual_fourteen_eighteen_one_thirteen_fifth_zero
          (t-1) K 9 e roomK canE prefix5
        omega
    · omega
  obtain ⟨c,cbit,q5,far4c,cfar5,low6value,value,correlation⟩ :=
    high_sixth_cell (q 5) (carry q (K-4)) (carry q (K-5))
      (carry q (K-6)) v bound5 (by omega) (by omega) (by omega)
      far45 reverse5 emitted5 high upper
  have low6 : carry q 6=c := by
    change (q 5+carry q 5)/10=c
    rw [low5]
    exact low6value
  have prefix6 : wordPrefix q 6=
      [14,18,10,4+9*carry q (K-3),9*carry q (K-4),9+9*c] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    simp [q0,q1,q2,q3,q4,q5,far2]
  exact ⟨upper,e,K,carry q (K-3),carry q (K-4),c,
    carry q (K-5),carry q (K-6),canE,ad,roomK,width,next,maps,one,
    by omega,by omega,cbit,by omega,by omega,far4le,far4c,cfar5,
    prefix6,value,correlation,low1,low2,by simpa [far2] using low3,
    low4,low5,low6,far1,far2,rfl,rfl,rfl,rfl⟩

end Direct196Overflow.BFiveFourteenTenFiveFourHighSixth

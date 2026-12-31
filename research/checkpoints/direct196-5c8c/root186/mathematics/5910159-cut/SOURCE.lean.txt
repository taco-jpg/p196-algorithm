import Lean
import P196.Direct196Overflow.BFiveNineTenFifteenFourSixth

/-! SOURCE_ONLY_UNCOMPILED.
Actual six-column cut for the retained [5,9,10,15,9] branch.
Every descent retains the SAME actual canonical predecessor. -/
namespace Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Actual196FourteenSourceNineReturnSlice (actual_width_four_positive growing_actual_interior_balance)
open _root_.Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuse5910159Parent[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth
  let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuse5910159Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem following_lower
    (q : Nat → Nat) (K i A p : Nat) (ad : Admissible K q)
    (positive : 0<i) (fit : i<K) (one : carry q K=1)
    (pbit : p<2) (previous : q (i-1)=A+9*p)
    (low : carry q i=p) (upper : carry q (K-i+1)=p) :
    A≤nextColumns q K i+1 := by
  have emitted := reuse5910159Ten[growing_emission] q K i ad positive fit one
  rw [previous,low] at emitted
  have reverse := (folded_carry_transition q K (i-1)
    (by omega) ad.2.2.2.1).2
  rw [show K-(i-1)=K-i+1 by omega,
    show K-1-(i-1)=K-i by omega,previous,upper] at reverse
  have bit := carry_bounded q K ad.2.2.1 (K-i) (by omega)
  exact (growing_output_bounds A p (nextColumns q K i)
    (q i) (carry q (K-i)) pbit (by omega)
    reverse.symm emitted).1

private theorem actual_one_seven_seven_eight_twelve_low_impossible
    (t n v : Nat) (d : Nat → Nat) (room : 7≤n) (small : v≤1)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[1,7,7,8,12,v]) : False := by
  have d0 : columnSum d n 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have clock := actual_width_four_positive t n d (by omega) can
  obtain ⟨e,K,canE,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d clock (by omega) can d0
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have width : K+1=n := by simpa [nextWidth,one] using next
  have out0 : nextColumns q K 0=1 := (maps 0 (by omega)).trans d0
  have out1 : nextColumns q K 1=7 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have out2 : nextColumns q K 2=7 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have out3 : nextColumns q K 3=8 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have out4 : nextColumns q K 4=12 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have out5 : nextColumns q K 5=v :=
    (maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)
  obtain ⟨q0,low1⟩ := reuse5910159Parent[growing_first] q K 1 ad (by omega)
    (by decide) (by decide) one out0
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 1 6 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1
    (by rw [show K-1+1=K by omega]; exact one) out1
  have bit1 := carry_bounded q K ad.2.2.1 (K-1) (by omega)
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance
    q K 2 6 1 (carry q (K-1)) ad
    (by decide) (by omega) one (by decide) (by decide) (by omega)
    q1 low2 (by rw [show K-2+1=K-1 by omega]) out2
  have bit2 := carry_bounded q K ad.2.2.1 (K-2) (by omega)
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance
    q K 3 1 7 (carry q (K-2)) ad
    (by decide) (by omega) one (by decide) (by decide) (by omega)
    q2 low3 (by rw [show K-3+1=K-2 by omega]) out3
  have bit3 := carry_bounded q K ad.2.2.1 (K-3) (by omega)
  obtain ⟨q4,low5⟩ := growing_actual_interior_balance
    q K 4 7 5 (carry q (K-3)) ad
    (by decide) (by omega) one (by decide) (by decide) (by omega)
    q3 low4 (by rw [show K-4+1=K-3 by omega]) out4
  have bit4 := carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have bound := following_lower q K 5 5 (carry q (K-4)) ad
    (by decide) (by omega) one (by omega) q4 low5
    (by rw [show K-5+1=K-4 by omega])
  rw [out5] at bound
  omega

theorem actual_two_fourteen_fourteen_seventeen_four_small_sixth_impossible
    (t n v : Nat) (d : Nat → Nat) (room : 7≤n)
    (small : v≤4)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[2,14,14,17,4,v]) : False := by
  obtain ⟨e,K,canE,ad,next,maps,upper⟩ :=
    reuse5910159Parent[previous_context] t n d (by omega) can
  let q := columnSum e K
  have out0 : nextColumns q K 0=2 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have out1 : nextColumns q K 1=14 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have out2 : nextColumns q K 2=14 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have out3 : nextColumns q K 3=17 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have out4 : nextColumns q K 4=4 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have out5 : nextColumns q K 5=v :=
    (maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)
  have zero : carry q K=0 := by
    by_cases h : carry q K=0
    · exact h
    · have bit := carry_bounded q K ad.2.2.1 K (by omega)
      have one : carry q K=1 := by omega
      obtain ⟨q0,low1⟩ := reuse5910159Parent[growing_first] q K 2 ad (by omega)
        (by decide) (by decide) one out0
      have second := reuse5910159Parent[following_upper] q K 1 2 1 ad
        (by decide) (by omega) one (by decide)
        (by simpa using q0) low1
        (by rw [show K-1+1=K by omega]; exact one)
      rw [out1] at second
      omega
  change nextWidth q K=n at next
  have width : K=n := by simpa [nextWidth,zero] using next
  subst K
  obtain ⟨value0,far1raw,low1⟩ :=
    reuse5910159Parent[ng_step] q n 0 0 0 2 ad (by omega) zero
      rfl zero out0
      (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=1 := by omega
  have far1 : carry q (n-1)=0 := by
    simpa using far1raw

  obtain ⟨value1,far2raw,low2⟩ :=
    reuse5910159Parent[ng_step] q n 1 0 0 14 ad (by omega) zero
      low1 far1 out1
      (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=7 := by omega
  have far2 : carry q (n-2)=0 := by
    simpa using far2raw

  obtain ⟨value2,far3raw,low3⟩ :=
    reuse5910159Parent[ng_step] q n 2 0 0 14 ad (by omega) zero
      low2 far2 out2
      (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=7 := by omega
  have far3 : carry q (n-3)=0 := by
    simpa using far3raw

  obtain ⟨value3,far4raw,low4⟩ :=
    reuse5910159Parent[ng_step] q n 3 0 0 17 ad (by omega) zero
      low3 far3 out3
      (by decide) (by decide) (by decide) (by decide)
  have q3 : q 3=8 := by omega
  have far4 : carry q (n-4)=1 := by
    simpa using far4raw

  obtain ⟨value4,far5raw,low5⟩ :=
    reuse5910159Parent[ng_step] q n 4 0 1 4 ad (by omega) zero
      low4 far4 out4
      (by decide) (by decide) (by decide) (by decide)
  have q4 : q 4=12 := by omega
  have far5 : carry q (n-5)=0 := by
    simpa using far5raw

  have cell5 := reuse5910159Ten[ng_cell] q n 5 1 0 v ad
    (by omega) zero low5 far5 out5
  have sixth : q 5≤1 := by
    rcases cell5 with ⟨bound,lobit,hibit,low,far,emitted⟩
    change carry q 6≤1 at lobit
    rcases (show carry q 6=0 ∨ carry q 6=1 by omega) with low0 | low1
    · omega
    · omega
  have source : wordPrefix q 6=[1,7,7,8,12,q 5] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[1,7,7,8,12,q 5]
    rw [q0,q1,q2,q3,q4]
  exact actual_one_seven_seven_eight_twelve_low_impossible
    (t-1) n (q 5) e room sixth canE source

end Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth

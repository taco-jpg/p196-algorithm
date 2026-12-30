import Lean
import P196.Direct196Overflow.BSixteenSeventeenThirteenNineHistory

/-! SOURCE_ONLY_UNCOMPILED.
The actual high [16,17,13,9] row has width at least10.
At the earlier shared [4,4,8,7] row, width9 forces nongrowth:
each possible width8 growing input has opposite values for its SAME middle carry.
The same argument applies to [2,2,4,3], forcing the already-excluded [1,1,2,1].
No local scalar cycle is asserted to be an actual orbit.
-/
namespace Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow)
open _root_.Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons actual_width_four_positive growing_four_frame image_four)
open _root_.Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "acceptedWidthTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "acceptedWidthTenHigh[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction
  let space := `Actual196TwoFourteenOuterOneZero
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem eight_growing_equal_pair_impossible
    (A : Nat) (pick : A=2 ∨ A=4) (q : Nat → Nat)
    (ad : Admissible 8 q) (one : carry q 8=1)
    (head : wordPrefix (nextColumns q 8) 4=[A,A,2*A,2*A-1]) : False := by
  obtain ⟨first,_tail⟩ := growing_four_frame A A (2*A) (2*A-1)
    (by omega) (by omega) q 8 ad (by decide) one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [first]
    rcases pick with rfl | rfl <;> decide
  have y1 : nextColumns q 8 1=A :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q 8 2=2*A :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q 8 3=2*A-1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have e1 := acceptedWidthTen[growing_emission] q 8 1 ad (by decide) (by decide) one
  have e2 := acceptedWidthTen[growing_emission] q 8 2 ad (by decide) (by decide) one
  have e3 := acceptedWidthTen[growing_emission] q 8 3 ad (by decide) (by decide) one
  rw [y1] at e1
  rw [y2] at e2
  rw [y3] at e3
  obtain ⟨l2,f1⟩ := folded_carry_transition q 8 1 (by decide) ad.2.2.2.1
  obtain ⟨l3,f2⟩ := folded_carry_transition q 8 2 (by decide) ad.2.2.2.1
  obtain ⟨l4,f3⟩ := folded_carry_transition q 8 3 (by decide) ad.2.2.2.1
  have q1bound := ad.2.2.1 1 (by decide)
  have q2bound := ad.2.2.1 2 (by decide)
  have q3bound := ad.2.2.1 3 (by decide)
  have bit2 := carry_bounded q 8 ad.2.2.1 2 (by decide)
  have bit3 := carry_bounded q 8 ad.2.2.1 3 (by decide)
  have bit4 := carry_bounded q 8 ad.2.2.1 4 (by decide)
  have bit5 := carry_bounded q 8 ad.2.2.1 5 (by decide)
  have bit6 := carry_bounded q 8 ad.2.2.1 6 (by decide)
  have bit7 := carry_bounded q 8 ad.2.2.1 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub,low1,first] at
    e1 e2 e3 l2 f1 l3 f2 l4 f3
  rcases pick with rfl | rfl <;> omega

private theorem previous_nine_nongrowing
    (t a b c v : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d 9)
    (head : wordPrefix (columnSum d 9) 4=[a,b,c,v])
    (exclude : ∀ q, Admissible 8 q → carry q 8=1 →
      wordPrefix (nextColumns q 8) 4=[a,b,c,v] → False) :
    ∃ r, Canonical (orbit 196 (t-1)) r 9 ∧
      NoOverflow [a,b,c,v] (wordPrefix (columnSum r 9) 4) 0 0 := by
  have positive := actual_width_four_positive t 9 d (by decide) can
  obtain ⟨r,R,canR,next,maps⟩ :=
    _root_.Direct196Overflow.ZeroGapASecondActual.previous_columns t 9 d positive can
  have ad : Admissible R (columnSum r R) := canonical_admissible _ _ _ canR
  have image : wordPrefix (nextColumns (columnSum r R) R) 4=[a,b,c,v] :=
    (image_four (columnSum r R) R 9 d (by decide) maps).trans head
  have zero : carry (columnSum r R) R=0 := by
    by_cases nonzero : carry (columnSum r R) R=0
    · exact nonzero
    · have bound := carry_bounded (columnSum r R) R ad.2.2.1 R (Nat.le_refl R)
      have one : carry (columnSum r R) R=1 := by omega
      have size : R+1=9 := by simpa [nextWidth,one] using next
      have width : R=8 := by omega
      subst R
      exact False.elim (exclude (columnSum r 8) ad one image)
  have width : R=9 := by simpa [nextWidth,zero] using next
  subst R
  exact ⟨r,canR,
    _root_.Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      (columnSum r 9) 9 4 [a,b,c,v] ad (by decide) zero image⟩

private theorem nongrowing_two_two_four_three (s : List Nat)
    (h : NoOverflow [2,2,4,3] s 0 0) : s=[1,1,2,1] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨source0,port0,low0⟩ :=
    nongrowing_inverse_unique 2 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have a0value : a0=1 := by simpa using source0
  have z0value : z0=0 := by simpa using port0
  rw [low0,z0value] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨source1,port1,low1⟩ :=
    nongrowing_inverse_unique 2 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have a1value : a1=1 := by simpa using source1
  have z1value : z1=0 := by simpa using port1
  rw [low1,z1value] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨source2,port2,low2⟩ :=
    nongrowing_inverse_unique 4 a2 0 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have a2value : a2=2 := by simpa using source2
  have z2value : z2=0 := by simpa using port2
  rw [low2,z2value] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨source3,port3,low3⟩ :=
    nongrowing_inverse_unique 3 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have a3value : a3=1 := by simpa using source3
  have z3value : z3=1 := by simpa using port3
  have empty : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,empty,a0value,a1value,a2value,a3value]

private theorem nongrowing_four_four_eight_seven (s : List Nat)
    (h : NoOverflow [4,4,8,7] s 0 0) : s=[2,2,4,3] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨source0,port0,low0⟩ :=
    nongrowing_inverse_unique 4 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have a0value : a0=2 := by simpa using source0
  have z0value : z0=0 := by simpa using port0
  rw [low0,z0value] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨source1,port1,low1⟩ :=
    nongrowing_inverse_unique 4 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have a1value : a1=2 := by simpa using source1
  have z1value : z1=0 := by simpa using port1
  rw [low1,z1value] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨source2,port2,low2⟩ :=
    nongrowing_inverse_unique 8 a2 0 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have a2value : a2=4 := by simpa using source2
  have z2value : z2=0 := by simpa using port2
  rw [low2,z2value] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨source3,port3,low3⟩ :=
    nongrowing_inverse_unique 7 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have a3value : a3=3 := by simpa using source3
  have z3value : z3=1 := by simpa using port3
  have empty : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,empty,a0value,a1value,a2value,a3value]

theorem actual_two_two_four_three_nine_impossible
    (t : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d 9)
    (head : wordPrefix (columnSum d 9) 4=[2,2,4,3]) : False := by
  obtain ⟨r,canR,no⟩ := previous_nine_nongrowing t 2 2 4 3 d can head
    (by
      intro q ad one image
      exact eight_growing_equal_pair_impossible 2 (Or.inl rfl) q ad one image)
  have previous := nongrowing_two_two_four_three _ no
  exact acceptedWidthTenHigh[actual_five_family_one_one_two_small_impossible]
    (t-1) 9 1 r (by decide) (by decide) canR previous

theorem actual_four_four_eight_seven_nine_impossible
    (t : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d 9)
    (head : wordPrefix (columnSum d 9) 4=[4,4,8,7]) : False := by
  obtain ⟨r,canR,no⟩ := previous_nine_nongrowing t 4 4 8 7 d can head
    (by
      intro q ad one image
      exact eight_growing_equal_pair_impossible 4 (Or.inr rfl) q ad one image)
  have previous := nongrowing_four_four_eight_seven _ no
  exact actual_two_two_four_three_nine_impossible (t-1) r canR previous

theorem actual_sixteen_seventeen_thirteen_nine_width_at_least_ten
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,17,13,9]) : 10≤n := by
  have history :=
    _root_.Direct196Overflow.BSixteenSeventeenThirteenNineHistory.previous_sixteen_seventeen_thirteen_nine
      t n d can head
  rcases history with ⟨_can,_head,room,_clock,r,s,_rfacts,sfacts,_corner⟩
  by_cases wide : 10≤n
  · exact wide
  · have width : n=9 := by omega
    subst n
    rcases sfacts with ⟨canS,_adS,_clockS,_nextS,_mapsS,_zeroS,headS,_restS⟩
    exact False.elim (actual_four_four_eight_seven_nine_impossible (t-2) s canS headS)

end Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen
#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_two_two_four_three_nine_impossible
#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_four_four_eight_seven_nine_impossible
#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_sixteen_seventeen_thirteen_nine_width_at_least_ten

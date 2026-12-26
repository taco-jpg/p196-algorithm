import P196.NeutralNineCap.FixedCarryFourThird
import P196.NeutralNineCap.FixedCarryFiveEightFourth
import P196.NeutralNineCap.FixedCarryMovingThird
import P196.NeutralNineCap.FixedCarryFourHighThirdScalars
import P196.NeutralNineCap.Charge
import Lean

/-!
Necessary fourth-cell restrictions for the original high-third branches behind
head four. Every projected row and reverse carry belongs to the same original
full ReturningNeutralRightCap. The actual phase-seven crop and actual rows
eight through twelve supply a local certificate, never a returned-tail premise.
All new source remains uncompiled and independently reviewable.
-/

namespace NeutralNineCap.FixedCarryFourHighThirdFourth

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

macro "savedFourHighPairData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFourThird
    `NeutralNineCap.FixedCarryFourThird.pair_trace_data))

macro "savedFourHighTripleBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveSevenThird
    `NeutralNineCap.FixedCarryFiveSevenThird.triple_bounds))

macro "savedFourHighPairCarry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveSevenThird
    `NeutralNineCap.FixedCarryFiveSevenThird.pair_carry_eq))

macro "savedFourHighThirdStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveSevenThird
    `NeutralNineCap.FixedCarryFiveSevenThird.third_step))

macro "savedFourHighRowTriple" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveSevenThird
    `NeutralNineCap.FixedCarryFiveSevenThird.row_triple))

macro "savedFourHighFourthBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveEightFourth
    `NeutralNineCap.FixedCarryFiveEightFourth.fourth_bounds))

macro "savedFourHighThirdCarry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveEightFourth
    `NeutralNineCap.FixedCarryFiveEightFourth.third_carry_eq))

macro "savedFourHighFourthStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryFiveEightFourth
    `NeutralNineCap.FixedCarryFiveEightFourth.fourth_step))

macro "savedFourHighMovingEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryMovingThird
    `NeutralNineCap.FixedCarryMovingThird.moving_third_equation))

macro "savedFourHighLocalEight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryMovingThird
    `NeutralNineCap.FixedCarryMovingThird.phase_eight_second_four))

macro "savedFourHighShiftEight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryMovingThird
    `NeutralNineCap.FixedCarryMovingThird.carry_shift_eight))

macro "savedFourHighLocalOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.FixedCarryMovingThird
    `NeutralNineCap.FixedCarryMovingThird.local_zero_options))

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev secondAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.headD 0
private abbrev thirdAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.tail.headD 0
private abbrev fourthAt (Q : Nat → List Nat) (t : Nat) : Nat :=
  (Q t).tail.tail.tail.headD 0
private abbrev pairCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (Q t).tail.tail.reverse (tableFrame (t%76)).highIn
private abbrev thirdCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (Q t).tail.tail.tail.reverse (tableFrame (t%76)).highIn
private abbrev fourthCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (Q t).tail.tail.tail.tail.reverse (tableFrame (t%76)).highIn

private theorem high_window_data (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u v w : Nat) (T : List Nat) (hroot : Q 0=4::u::v::w::T) :
    u=9 ∧ FourHighThirdScalars.Window
      (thirdAt Q) (fourthAt Q) (thirdCarry Q) (fourthCarry Q)
      (secondAt Q 8) v w := by
  have hw4 : 4≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  have hw : 3≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  have p := savedFourHighPairData Q h u (v::w::T) hroot
  have x0 : headAt Q 0=4 := p.h0
  have x1 : headAt Q 1=14 := p.h1
  have x2 : headAt Q 2=9 := p.h2
  have x3 : headAt Q 3=9 := p.h3
  have x4 : headAt Q 4=9 := p.h4
  have x5 : headAt Q 5=9 := p.h5
  have x6 : headAt Q 6=9 := p.h6
  have y0 : secondAt Q 0=9 := p.s0
  have y1 : secondAt Q 1=14 := p.s1
  have y2 : secondAt Q 2=9 := p.s2
  have y3 : secondAt Q 3=9 := p.s3
  have y4 : secondAt Q 4=9 := p.s4
  have y5 : secondAt Q 5=9 := p.s5
  have y6 : secondAt Q 6=9 := p.s6
  have b0 : pairCarry Q 0=1 := p.b0
  have b1 : pairCarry Q 1=0 := p.b1
  have b2 : pairCarry Q 2=1 := p.b2
  have b3 : pairCarry Q 3=0 := p.b3
  have b4 : pairCarry Q 4=0 := p.b4
  have b5 : pairCarry Q 5=1 := p.b5
  have b6 : pairCarry Q 6=1 := p.b6
  have b7 : pairCarry Q 7=0 := p.b7
  have bounds : ∀ t, t<8 → thirdAt Q t≤18 ∧ thirdCarry Q t≤1 := by
    intro t ht
    exact savedFourHighTripleBounds (fixedCarry 0) Q h hw t (by omega)
  have ce : ∀ t, t<8 → pairCarry Q t=(thirdAt Q t+thirdCarry Q t)/10 := by
    intro t ht
    exact savedFourHighPairCarry (fixedCarry 0) Q h hw t (by omega)
  have q0 := (ce 0 (by decide)).symm.trans b0
  have q1 := (ce 1 (by decide)).symm.trans b1
  have q2 := (ce 2 (by decide)).symm.trans b2
  have q3 := (ce 3 (by decide)).symm.trans b3
  have q4 := (ce 4 (by decide)).symm.trans b4
  have q5 := (ce 5 (by decide)).symm.trans b5
  have q6 := (ce 6 (by decide)).symm.trans b6
  have q7 := (ce 7 (by decide)).symm.trans b7
  have e0 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    0 (by decide) true (by decide) (by decide)
  change thirdAt Q 1=(thirdAt Q 0+(secondAt Q 0+(headAt Q 0+1)/10)/10)%10+
    (secondAt Q 0+(thirdAt Q 0+thirdCarry Q 0)/10)%10 at e0
  rw [y0,x0,q0] at e0
  change thirdAt Q 1=thirdAt Q 0%10 at e0
  have v0 : thirdAt Q 0=v := by simp [thirdAt,hroot]
  have v1 : thirdAt Q 1=v%10 := by simpa only [v0] using e0
  have e1 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    1 (by decide) false (by decide) (by decide)
  change thirdAt Q 2=(thirdAt Q 1+(secondAt Q 1+(headAt Q 1+0)/10)/10)%10+
    (thirdAt Q 1+thirdCarry Q 1)%10 at e1
  rw [y1,x1] at e1
  change thirdAt Q 2=(thirdAt Q 1+1)%10+(thirdAt Q 1+thirdCarry Q 1)%10 at e1
  have e2 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    2 (by decide) true (by decide) (by decide)
  change thirdAt Q 3=(thirdAt Q 2+(secondAt Q 2+(headAt Q 2+0)/10)/10)%10+
    (secondAt Q 2+(thirdAt Q 2+thirdCarry Q 2)/10)%10 at e2
  rw [y2,x2,q2] at e2
  change thirdAt Q 3=thirdAt Q 2%10 at e2
  have e3 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    3 (by decide) false (by decide) (by decide)
  change thirdAt Q 4=(thirdAt Q 3+(secondAt Q 3+(headAt Q 3+1)/10)/10)%10+
    (thirdAt Q 3+thirdCarry Q 3)%10 at e3
  rw [y3,x3] at e3
  change thirdAt Q 4=(thirdAt Q 3+1)%10+(thirdAt Q 3+thirdCarry Q 3)%10 at e3
  have e4 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    4 (by decide) true (by decide) (by decide)
  change thirdAt Q 5=(thirdAt Q 4+(secondAt Q 4+(headAt Q 4+1)/10)/10)%10+
    (secondAt Q 4+(thirdAt Q 4+thirdCarry Q 4)/10)%10 at e4
  rw [y4,x4,q4] at e4
  change thirdAt Q 5=(thirdAt Q 4+1)%10+9 at e4
  have e5 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    5 (by decide) false (by decide) (by decide)
  change thirdAt Q 6=(thirdAt Q 5+(secondAt Q 5+(headAt Q 5+0)/10)/10)%10+
    (thirdAt Q 5+thirdCarry Q 5)%10 at e5
  rw [y5,x5] at e5
  change thirdAt Q 6=thirdAt Q 5%10+(thirdAt Q 5+thirdCarry Q 5)%10 at e5
  have e6 := savedFourHighThirdStep (fixedCarry 0) Q h hw
    6 (by decide) true (by decide) (by decide)
  change thirdAt Q 7=(thirdAt Q 6+(secondAt Q 6+(headAt Q 6+0)/10)/10)%10+
    (secondAt Q 6+(thirdAt Q 6+thirdCarry Q 6)/10)%10 at e6
  rw [y6,x6,q6] at e6
  change thirdAt Q 7=thirdAt Q 6%10 at e6

  have x7 : headAt Q 7=9 := p.h7
  have x8 : headAt Q 8=9 := p.h8
  have y7 : secondAt Q 7=9 := p.s7
  have w0 : fourthAt Q 0=w := by simp [fourthAt,hroot]
  have fbounds : ∀ t, t<8 → fourthAt Q t≤18 ∧ fourthCarry Q t≤1 := by
    intro t ht
    exact savedFourHighFourthBounds (fixedCarry 0) Q h hw4 t (by omega)
  have de : ∀ t, t<8 →
      thirdCarry Q t=(fourthAt Q t+fourthCarry Q t)/10 := by
    intro t ht
    exact savedFourHighThirdCarry (fixedCarry 0) Q h hw4 t (by omega)
  have de0 := de 0 (by decide)
  have de2 := de 2 (by decide)
  have de4 := de 4 (by decide)
  have de6 := de 6 (by decide)
  have f0 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    0 (by decide) true (by decide) (by decide)
  change fourthAt Q 1=
    (fourthAt Q 0+(thirdAt Q 0+(secondAt Q 0+(headAt Q 0+1)/10)/10)/10)%10+
    (thirdAt Q 0+(fourthAt Q 0+fourthCarry Q 0)/10)%10 at f0
  rw [←de0,y0,x0,v0,w0] at f0
  change fourthAt Q 1=(w+v/10)%10+(v+thirdCarry Q 0)%10 at f0
  have f1 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    1 (by decide) false (by decide) (by decide)
  change fourthAt Q 2=
    (fourthAt Q 1+(thirdAt Q 1+(secondAt Q 1+(headAt Q 1+0)/10)/10)/10)%10+
    (fourthAt Q 1+fourthCarry Q 1)%10 at f1
  rw [y1,x1] at f1
  change fourthAt Q 2=(fourthAt Q 1+(thirdAt Q 1+1)/10)%10+
    (fourthAt Q 1+fourthCarry Q 1)%10 at f1
  have f2 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    2 (by decide) true (by decide) (by decide)
  change fourthAt Q 3=
    (fourthAt Q 2+(thirdAt Q 2+(secondAt Q 2+(headAt Q 2+0)/10)/10)/10)%10+
    (thirdAt Q 2+(fourthAt Q 2+fourthCarry Q 2)/10)%10 at f2
  rw [←de2,y2,x2] at f2
  change fourthAt Q 3=(fourthAt Q 2+thirdAt Q 2/10)%10+
    (thirdAt Q 2+thirdCarry Q 2)%10 at f2
  have f3 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    3 (by decide) false (by decide) (by decide)
  change fourthAt Q 4=
    (fourthAt Q 3+(thirdAt Q 3+(secondAt Q 3+(headAt Q 3+1)/10)/10)/10)%10+
    (fourthAt Q 3+fourthCarry Q 3)%10 at f3
  rw [y3,x3] at f3
  change fourthAt Q 4=(fourthAt Q 3+(thirdAt Q 3+1)/10)%10+
    (fourthAt Q 3+fourthCarry Q 3)%10 at f3
  have f4 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    4 (by decide) true (by decide) (by decide)
  change fourthAt Q 5=
    (fourthAt Q 4+(thirdAt Q 4+(secondAt Q 4+(headAt Q 4+1)/10)/10)/10)%10+
    (thirdAt Q 4+(fourthAt Q 4+fourthCarry Q 4)/10)%10 at f4
  rw [←de4,y4,x4] at f4
  change fourthAt Q 5=(fourthAt Q 4+(thirdAt Q 4+1)/10)%10+
    (thirdAt Q 4+thirdCarry Q 4)%10 at f4
  have f5 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    5 (by decide) false (by decide) (by decide)
  change fourthAt Q 6=
    (fourthAt Q 5+(thirdAt Q 5+(secondAt Q 5+(headAt Q 5+0)/10)/10)/10)%10+
    (fourthAt Q 5+fourthCarry Q 5)%10 at f5
  rw [y5,x5] at f5
  change fourthAt Q 6=(fourthAt Q 5+thirdAt Q 5/10)%10+
    (fourthAt Q 5+fourthCarry Q 5)%10 at f5
  have f6 := savedFourHighFourthStep (fixedCarry 0) Q h hw4
    6 (by decide) true (by decide) (by decide)
  change fourthAt Q 7=
    (fourthAt Q 6+(thirdAt Q 6+(secondAt Q 6+(headAt Q 6+0)/10)/10)/10)%10+
    (thirdAt Q 6+(fourthAt Q 6+fourthCarry Q 6)/10)%10 at f6
  rw [←de6,y6,x6] at f6
  change fourthAt Q 7=(fourthAt Q 6+thirdAt Q 6/10)%10+
    (thirdAt Q 6+thirdCarry Q 6)%10 at f6

  have rr7 : Q 7=headAt Q 7::secondAt Q 7::thirdAt Q 7::
      (Q 7).tail.tail.tail :=
    savedFourHighRowTriple (fixedCarry 0) Q h hw 7 (by decide)
  have rr8 : Q 8=headAt Q 8::secondAt Q 8::thirdAt Q 8::
      (Q 8).tail.tail.tail :=
    savedFourHighRowTriple (fixedCarry 0) Q h hw 8 (by decide)
  have r7 : Q 7=9::9::thirdAt Q 7::(Q 7).tail.tail.tail := by
    simpa only [x7,y7] using rr7
  have r8 : Q 8=9::secondAt Q 8::thirdAt Q 8::(Q 8).tail.tail.tail := by
    simpa only [x8] using rr8
  have ha : Accept (rightFrame (tableFrame 7) (fixedCarry 0 7)
      (9*fixedCarry 0 7) 9)
      (9::9::9::9::thirdAt Q 7::(Q 7).tail.tail.tail)
      (9::9::9::secondAt Q 8::thirdAt Q 8::(Q 8).tail.tail.tail) := by
    have hh := (h 7 (by decide)).2
    change Accept (rightFrame (tableFrame 7) (fixedCarry 0 7)
      (9*fixedCarry 0 7) 9) (9::9::Q 7) (9::9::Q 8) at hh
    rw [r7,r8] at hh
    exact hh
  have hm := savedFourHighMovingEq (tableFrame 7) (fixedCarry 0 7)
    9 9 (thirdAt Q 7) 9 (secondAt Q 8) (Q 7).tail.tail.tail
    (thirdAt Q 8::(Q 8).tail.tail.tail) (h 7 (by decide)).1
    (original_high_in_le 7 (by decide)) (by decide) (by decide) ha
  change secondAt Q 8=(thirdAt Q 7+1)%10+
    (thirdAt Q 7+thirdCarry Q 7)%10 at hm
  have local8 := savedFourHighLocalEight (fixedCarry 0) Q h
    (secondAt Q 8) (thirdAt Q 8::(Q 8).tail.tail.tail) r8
  rw [savedFourHighShiftEight 0] at local8
  have options8 := savedFourHighLocalOptions (secondAt Q 8) local8
  have bounds8 : 4≤secondAt Q 8 ∧ secondAt Q 8≤9 := by
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at options8
    omega
  have hu : u=9 := by simpa [secondAt,hroot] using y0
  exact ⟨hu,{
    w0 := w0
    vb := fun t ht => (bounds t ht).1
    wb := fun t ht => (fbounds t ht).1
    db := fun t ht => (bounds t ht).2
    eb := fun t ht => (fbounds t ht).2
    de := de
    t1 := v1
    t2 := e1
    t3 := e2
    t4 := e3
    t5 := e4
    t6 := e5
    t7 := e6
    q4 := q4
    q5 := q5
    q6 := q6
    q7 := q7
    f1 := f0
    f2 := f1
    f3 := f2
    f4 := f3
    f5 := f4
    f6 := f5
    f7 := f6
    move := hm
    move_bounds := bounds8
  }⟩

/-- The original third-fifteen branch has eleven possible fourth cells. -/
theorem fixed_zero_four_fifteen_fourth_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u w : Nat) (T : List Nat) (hroot : Q 0=4::u::15::w::T) :
    u=9 ∧ w∈[2,4,6,7,8,11,13,15,16,17,18] := by
  obtain ⟨hu,z⟩ := high_window_data Q h u 15 w T hroot
  exact ⟨hu,FourHighThirdScalars.fifteen_root_options z⟩

/-- The original third-sixteen branch has four possible fourth cells. -/
theorem fixed_zero_four_sixteen_fourth_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u w : Nat) (T : List Nat) (hroot : Q 0=4::u::16::w::T) :
    u=9 ∧ w∈[2,7,11,16] := by
  obtain ⟨hu,z⟩ := high_window_data Q h u 16 w T hroot
  exact ⟨hu,FourHighThirdScalars.sixteen_root_options z⟩

/-- The prescribed compatible terminal sets sharpen the high-third branches
using the original signed charge.  The third-fifteen/fourth-eight case remains. -/
theorem fixed_zero_four_high_third_terminal_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u v w d e : Nat) (hroot : Q 0=[4,u,v,w,d,e,4])
    (hv : v∈[15,16])
    (hd : d∈[1,3,5,10,12,14]) (he : e∈[1,10]) :
    u=9 ∧ ((v=15 ∧ w∈[2,4,6,8,11,13,15,17]) ∨
      (v=16 ∧ w∈[7,16])) := by
  obtain ⟨hu,z⟩ := high_window_data Q h u v w [d,e,4] hroot
  have hc := returning_neutral_root_charge (fixedCarry 0) Q
    (returning_neutral_constant_width (fixedCarry 0) Q h)
    (returning_neutral_positive_width (fixedCarry 0) Q h) h
  have hc7 : Agent2Exterior.alternatingSum [4,9,v,w,d,e,4]%11=1 := by
    simpa [hroot,hu] using hc
  have hexpression : Agent2Exterior.alternatingSum [4,9,v,w,d,e,4]=
      (v:Int)-(w:Int)+(d:Int)-(e:Int)-1 := by
    simp only [Agent2Exterior.alternatingSum]
    omega
  rw [hexpression] at hc7
  refine ⟨hu,?_⟩
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · have hw := FourHighThirdScalars.fifteen_root_options z
    exact Or.inl ⟨rfl,FourHighThirdScalars.fifteen_terminal_options w d e hw hd he hc7⟩
  · have hw := FourHighThirdScalars.sixteen_root_options z
    exact Or.inr ⟨rfl,FourHighThirdScalars.sixteen_terminal_options w d e hw hd he hc7⟩

#print axioms fixed_zero_four_fifteen_fourth_options
#print axioms fixed_zero_four_sixteen_fourth_options
#print axioms fixed_zero_four_high_third_terminal_options

end NeutralNineCap.FixedCarryFourHighThirdFourth

import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Direct196Overflow.SelectedXSeventhSevenScalar
import P196.Direct196Overflow.SelectedHighSeventhFlatScalar

/-! SOURCE_ONLY_UNCOMPILED. Physical binding of the SAME seven-map X15,7
history. The eighth-column lower bound and original reflected ports remain. -/
namespace Direct196Overflow.SelectedXSeventhSevenPhysical
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.SelectedXSeventhSevenScalar
open Direct196Overflow.SelectedHighSeventhFlatScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

macro "xSevenGrowingEmission" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw⟩

theorem seven_physical_steps_x_fifteen_seven
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 8≤J)
    (ax : Admissible J x) (aw : Admissible J w)
    (av : Admissible (J+1) v) (au : Admissible (J+2) u)
    (a3 : Admissible (J+2) r3) (a2 : Admissible (J+2) r2)
    (a1 : Admissible (J+2) r1)
    (zx : carry x J=0) (gw : carry w J=1)
    (gv : carry v (J+1)=1) (zu : carry u (J+2)=0)
    (z3 : carry r3 (J+2)=0) (z2 : carry r2 (J+2)=0)
    (z1 : carry r1 (J+2)=0)
    (mx : ∀ i,i<J → nextColumns x J i=w i)
    (mw : ∀ i,i<J+1 → nextColumns w J i=v i)
    (mv : ∀ i,i<J+2 → nextColumns v (J+1) i=u i)
    (mu : ∀ i,i<J+2 → nextColumns u (J+2) i=r3 i)
    (m3 : ∀ i,i<J+2 → nextColumns r3 (J+2) i=r2 i)
    (m2 : ∀ i,i<J+2 → nextColumns r2 (J+2) i=r1 i)
    (m1 : ∀ i,i<J+2 → nextColumns r1 (J+2) i=d i)
    (hx : wordPrefix x 7=[4,9,15,5,11,15,7])
    (xEighth : 7≤x 7)
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0]) :
    d 4=13 ∧ 15≤d 5 := by
  have x_0 : x 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hx
  have x_1 : x 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hx
  have x_2 : x 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hx
  have x_3 : x 3=5 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hx
  have x_4 : x 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hx
  have x_5 : x 5=15 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hx
  have x_6 : x 6=7 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hx
  have w_0 : w 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hw
  have w_1 : w 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hw
  have w_2 : w 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hw
  have w_3 : w 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hw
  have w_4 : w 4=3 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hw
  have v_0 : v 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hv
  have v_1 : v 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hv
  have v_2 : v 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hv
  have v_3 : v 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hv
  have v_4 : v 4=6 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hv
  have u_0 : u 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hu
  have u_1 : u 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hu
  have u_2 : u 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hu
  have u_3 : u 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hu
  have u_4 : u 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hu
  have r3_0 : r3 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) h3
  have r3_1 : r3 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) h3
  have r3_2 : r3 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) h3
  have r3_3 : r3 3=10 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) h3
  have r2_0 : r2 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) h2
  have r2_1 : r2 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) h2
  have r2_2 : r2 2=1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) h2
  have r2_3 : r2 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) h2
  have r1_0 : r1 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) h1
  have r1_1 : r1 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) h1
  have r1_2 : r1 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) h1
  have r1_3 : r1 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) h1
  have xLow5 : carry x 5=1 := by
    simp only [carry,x_0,x_1,x_2,x_3,x_4,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have xLow6 : carry x 6=1 := by
    simp only [carry,x_0,x_1,x_2,x_3,x_4,x_5,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have xLow7 : carry x 7=0 := by
    simp only [carry,x_0,x_1,x_2,x_3,x_4,x_5,x_6,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have wLow5 : carry w 5=0 := by
    simp only [carry,w_0,w_1,w_2,w_3,w_4,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have vLow5 : carry v 5=0 := by
    simp only [carry,v_0,v_1,v_2,v_3,v_4,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have uLow4 : carry u 4=0 := by
    simp only [carry,u_0,u_1,u_2,u_3,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have uLow5 : carry u 5=1 := by
    simp only [carry,u_0,u_1,u_2,u_3,u_4,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have r3Low4 : carry r3 4=1 := by
    simp only [carry,r3_0,r3_1,r3_2,r3_3,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have r2Low4 : carry r2 4=0 := by
    simp only [carry,r2_0,r2_1,r2_2,r2_3,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have r1Low4 : carry r1 4=0 := by
    simp only [carry,r1_0,r1_1,r1_2,r1_3,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have wLow6 : carry w 6=w 5/10 := by
    change (w 5+carry w 5)/10=w 5/10
    rw [wLow5,Nat.add_zero]
  have wLow7 : carry w 7=(w 6+w 5/10)/10 := by
    change (w 6+carry w 6)/10=(w 6+w 5/10)/10
    rw [wLow6]
  have vLow6 : carry v 6=v 5/10 := by
    change (v 5+carry v 5)/10=v 5/10
    rw [vLow5,Nat.add_zero]
  have vLow7 : carry v 7=(v 6+v 5/10)/10 := by
    change (v 6+carry v 6)/10=(v 6+v 5/10)/10
    rw [vLow6]
  have r3Low5 : carry r3 5=(r3 4+1)/10 := by
    change (r3 4+carry r3 4)/10=(r3 4+1)/10
    rw [r3Low4]
  have r3Low6 : carry r3 6=(r3 5+(r3 4+1)/10)/10 := by
    change (r3 5+carry r3 5)/10=(r3 5+(r3 4+1)/10)/10
    rw [r3Low5]
  have r2Low5 : carry r2 5=r2 4/10 := by
    change (r2 4+carry r2 4)/10=r2 4/10
    rw [r2Low4,Nat.add_zero]
  have r2Low6 : carry r2 6=(r2 5+r2 4/10)/10 := by
    change (r2 5+carry r2 5)/10=(r2 5+r2 4/10)/10
    rw [r2Low5]
  have r1Low5 : carry r1 5=r1 4/10 := by
    change (r1 4+carry r1 4)/10=r1 4/10
    rw [r1Low4,Nat.add_zero]
  have xFar7Bit : carry x (J-7)≤1 :=
    carry_bounded x (J) ax.2.2.1 (J-7) (by omega)
  have xFar8Bit : carry x (J-8)≤1 :=
    carry_bounded x (J) ax.2.2.1 (J-8) (by omega)
  have xFar6 := (folded_carry_transition x (J) 6 (by omega) ax.2.2.2.1).2
  rw [show J-1-6=J-7 by omega] at xFar6
  have xFar7 := (folded_carry_transition x (J) 7 (by omega) ax.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at xFar7
  have wFar6Bit : carry w (J-6)≤1 :=
    carry_bounded w (J) aw.2.2.1 (J-6) (by omega)
  have wFar7Bit : carry w (J-7)≤1 :=
    carry_bounded w (J) aw.2.2.1 (J-7) (by omega)
  have wFar8Bit : carry w (J-8)≤1 :=
    carry_bounded w (J) aw.2.2.1 (J-8) (by omega)
  have wFar5 := (folded_carry_transition w (J) 5 (by omega) aw.2.2.2.1).2
  rw [show J-1-5=J-6 by omega] at wFar5
  have wFar6 := (folded_carry_transition w (J) 6 (by omega) aw.2.2.2.1).2
  rw [show J-1-6=J-7 by omega] at wFar6
  have wFar7 := (folded_carry_transition w (J) 7 (by omega) aw.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at wFar7
  have vFar6Bit : carry v (J+1-6)≤1 :=
    carry_bounded v (J+1) av.2.2.1 (J+1-6) (by omega)
  have vFar7Bit : carry v (J+1-7)≤1 :=
    carry_bounded v (J+1) av.2.2.1 (J+1-7) (by omega)
  have vFar8Bit : carry v (J+1-8)≤1 :=
    carry_bounded v (J+1) av.2.2.1 (J+1-8) (by omega)
  have vFar5 := (folded_carry_transition v (J+1) 5 (by omega) av.2.2.2.1).2
  rw [show J+1-1-5=J+1-6 by omega] at vFar5
  have vFar6 := (folded_carry_transition v (J+1) 6 (by omega) av.2.2.2.1).2
  rw [show J+1-1-6=J+1-7 by omega] at vFar6
  have vFar7 := (folded_carry_transition v (J+1) 7 (by omega) av.2.2.2.1).2
  rw [show J+1-1-7=J+1-8 by omega] at vFar7
  have uFar6Bit : carry u (J+2-6)≤1 :=
    carry_bounded u (J+2) au.2.2.1 (J+2-6) (by omega)
  have uFar7Bit : carry u (J+2-7)≤1 :=
    carry_bounded u (J+2) au.2.2.1 (J+2-7) (by omega)
  have uFar8Bit : carry u (J+2-8)≤1 :=
    carry_bounded u (J+2) au.2.2.1 (J+2-8) (by omega)
  have uFar5 := (folded_carry_transition u (J+2) 5 (by omega) au.2.2.2.1).2
  rw [show J+2-1-5=J+2-6 by omega] at uFar5
  have uFar6 := (folded_carry_transition u (J+2) 6 (by omega) au.2.2.2.1).2
  rw [show J+2-1-6=J+2-7 by omega] at uFar6
  have uFar7 := (folded_carry_transition u (J+2) 7 (by omega) au.2.2.2.1).2
  rw [show J+2-1-7=J+2-8 by omega] at uFar7
  have r3Far6Bit : carry r3 (J+2-6)≤1 :=
    carry_bounded r3 (J+2) a3.2.2.1 (J+2-6) (by omega)
  have r3Far7Bit : carry r3 (J+2-7)≤1 :=
    carry_bounded r3 (J+2) a3.2.2.1 (J+2-7) (by omega)
  have r3Far5 := (folded_carry_transition r3 (J+2) 5 (by omega) a3.2.2.2.1).2
  rw [show J+2-1-5=J+2-6 by omega] at r3Far5
  have r3Far6 := (folded_carry_transition r3 (J+2) 6 (by omega) a3.2.2.2.1).2
  rw [show J+2-1-6=J+2-7 by omega] at r3Far6
  have r2Far6Bit : carry r2 (J+2-6)≤1 :=
    carry_bounded r2 (J+2) a2.2.2.1 (J+2-6) (by omega)
  have r2Far7Bit : carry r2 (J+2-7)≤1 :=
    carry_bounded r2 (J+2) a2.2.2.1 (J+2-7) (by omega)
  have r2Far5 := (folded_carry_transition r2 (J+2) 5 (by omega) a2.2.2.2.1).2
  rw [show J+2-1-5=J+2-6 by omega] at r2Far5
  have r2Far6 := (folded_carry_transition r2 (J+2) 6 (by omega) a2.2.2.2.1).2
  rw [show J+2-1-6=J+2-7 by omega] at r2Far6
  have r1Far6Bit : carry r1 (J+2-6)≤1 :=
    carry_bounded r1 (J+2) a1.2.2.1 (J+2-6) (by omega)
  have r1Far7Bit : carry r1 (J+2-7)≤1 :=
    carry_bounded r1 (J+2) a1.2.2.1 (J+2-7) (by omega)
  have r1Far5 := (folded_carry_transition r1 (J+2) 5 (by omega) a1.2.2.2.1).2
  rw [show J+2-1-5=J+2-6 by omega] at r1Far5
  have r1Far6 := (folded_carry_transition r1 (J+2) 6 (by omega) a1.2.2.2.1).2
  rw [show J+2-1-6=J+2-7 by omega] at r1Far6
  have xFar6Zero : carry x (J-6)=0 := by
    rw [x_6] at xFar6
    omega
  have xw6 := folded_emission_no_overflow x (J) 5 (by omega) ax.2.2.2.1 zx
  rw [mx 5 (by omega),show J-1-5=J-6 by omega,x_5,xLow5,xFar6Zero] at xw6
  have xw7 := folded_emission_no_overflow x (J) 6 (by omega) ax.2.2.2.1 zx
  rw [mx 6 (by omega),show J-1-6=J-7 by omega,x_6,xLow6] at xw7
  have xw8 := folded_emission_no_overflow x (J) 7 (by omega) ax.2.2.2.1 zx
  rw [mx 7 (by omega),show J-1-7=J-8 by omega,xLow7,Nat.add_zero] at xw8
  have wv6 := xSevenGrowingEmission w (J) 5 aw (by decide) (by omega) gw
  rw [mw 5 (by omega),wLow5,Nat.add_zero,w_4,wFar5] at wv6
  have wv7 := xSevenGrowingEmission w (J) 6 aw (by decide) (by omega) gw
  rw [mw 6 (by omega),wLow6] at wv7
  have wv8 := xSevenGrowingEmission w (J) 7 aw (by decide) (by omega) gw
  rw [mw 7 (by omega),wLow7] at wv8
  have vu6 := xSevenGrowingEmission v (J+1) 5 av (by decide) (by omega) gv
  rw [mv 5 (by omega),vLow5,Nat.add_zero,v_4,vFar5] at vu6
  have vu7 := xSevenGrowingEmission v (J+1) 6 av (by decide) (by omega) gv
  rw [mv 6 (by omega),vLow6] at vu7
  have vu8 := xSevenGrowingEmission v (J+1) 7 av (by decide) (by omega) gv
  rw [mv 7 (by omega),vLow7] at vu8
  have xThree := three_steps_x_fifteen_seven_scalar
    (x 7) (w 5) (w 6) (w 7) (v 5) (v 6) (v 7) (u 5) (u 6) (u 7)
    (carry x (J-7)) (carry x (J-8))
    (carry w (J-6)) (carry w (J-7)) (carry w (J-8))
    (carry v (J+1-6)) (carry v (J+1-7)) (carry v (J+1-8))
    (carry u (J+2-7)) (carry u (J+2-8))
    xEighth xFar7Bit xFar8Bit wFar6Bit wFar7Bit wFar8Bit
    vFar6Bit vFar7Bit vFar8Bit uFar7Bit uFar8Bit
    xFar7 xw6 xw7 xw8 wFar6 wFar7 wv6 wv7 wv8
    vFar6 vFar7 vu6 vu7 vu8 uFar7
  have uLow6 : carry u 6=1 := by
    change (u 5+carry u 5)/10=1
    rw [uLow5,xThree.1] <;> decide
  have ur3f := folded_emission_no_overflow u (J+2) 4 (by omega) au.2.2.2.1 zu
  rw [mu 4 (by omega),show J+2-1-4=J+2-5 by omega,u_4,uLow4,Nat.add_zero,uFar5,xThree.1] at ur3f
  have ur3s := folded_emission_no_overflow u (J+2) 5 (by omega) au.2.2.2.1 zu
  rw [mu 5 (by omega),show J+2-1-5=J+2-6 by omega,xThree.1,uLow5] at ur3s
  have ur3t := folded_emission_no_overflow u (J+2) 6 (by omega) au.2.2.2.1 zu
  rw [mu 6 (by omega),show J+2-1-6=J+2-7 by omega,uLow6] at ur3t
  have r3r2f := folded_emission_no_overflow r3 (J+2) 4 (by omega) a3.2.2.2.1 z3
  rw [m3 4 (by omega),show J+2-1-4=J+2-5 by omega,r3Low4,r3Far5] at r3r2f
  have r3r2s := folded_emission_no_overflow r3 (J+2) 5 (by omega) a3.2.2.2.1 z3
  rw [m3 5 (by omega),show J+2-1-5=J+2-6 by omega,r3Low5] at r3r2s
  have r3r2t := folded_emission_no_overflow r3 (J+2) 6 (by omega) a3.2.2.2.1 z3
  rw [m3 6 (by omega),show J+2-1-6=J+2-7 by omega,r3Low6] at r3r2t
  have r2r1f := folded_emission_no_overflow r2 (J+2) 4 (by omega) a2.2.2.2.1 z2
  rw [m2 4 (by omega),show J+2-1-4=J+2-5 by omega,r2Low4,Nat.add_zero,r2Far5] at r2r1f
  have r2r1s := folded_emission_no_overflow r2 (J+2) 5 (by omega) a2.2.2.2.1 z2
  rw [m2 5 (by omega),show J+2-1-5=J+2-6 by omega,r2Low5] at r2r1s
  have r2r1t := folded_emission_no_overflow r2 (J+2) 6 (by omega) a2.2.2.2.1 z2
  rw [m2 6 (by omega),show J+2-1-6=J+2-7 by omega,r2Low6] at r2r1t
  have r1df := folded_emission_no_overflow r1 (J+2) 4 (by omega) a1.2.2.2.1 z1
  rw [m1 4 (by omega),show J+2-1-4=J+2-5 by omega,r1Low4,Nat.add_zero,r1Far5] at r1df
  have r1ds := folded_emission_no_overflow r1 (J+2) 5 (by omega) a1.2.2.2.1 z1
  rw [m1 5 (by omega),show J+2-1-5=J+2-6 by omega,r1Low5] at r1ds
  exact four_flat_high_seventh_scalar
    (u 6) (r3 4) (r3 5) (r3 6) (r2 4) (r2 5) (r2 6)
    (r1 4) (r1 5) (r1 6) (d 4) (d 5)
    (carry u (J+2-6)) (carry u (J+2-7))
    (carry r3 (J+2-6)) (carry r3 (J+2-7))
    (carry r2 (J+2-6)) (carry r2 (J+2-7))
    (carry r1 (J+2-6)) (carry r1 (J+2-7))
    xThree.2.1 xThree.2.2.1 uFar6Bit uFar7Bit r3Far6Bit r3Far7Bit
    r2Far6Bit r2Far7Bit r1Far6Bit r1Far7Bit xThree.2.2.2
    uFar6 ur3f ur3s ur3t r3Far6 r3r2f r3r2s r3r2t
    r2Far6 r2r1f r2r1s r2r1t r1Far6 r1df r1ds

/-- Conditional on the original selected-future port; no generic16840 exclusion. -/
theorem selected_thirteen_port_x_fifteen_seven_impossible
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 8≤J)
    (ax : Admissible J x) (aw : Admissible J w)
    (av : Admissible (J+1) v) (au : Admissible (J+2) u)
    (a3 : Admissible (J+2) r3) (a2 : Admissible (J+2) r2)
    (a1 : Admissible (J+2) r1)
    (zx : carry x J=0) (gw : carry w J=1)
    (gv : carry v (J+1)=1) (zu : carry u (J+2)=0)
    (z3 : carry r3 (J+2)=0) (z2 : carry r2 (J+2)=0)
    (z1 : carry r1 (J+2)=0)
    (mx : ∀ i,i<J → nextColumns x J i=w i)
    (mw : ∀ i,i<J+1 → nextColumns w J i=v i)
    (mv : ∀ i,i<J+2 → nextColumns v (J+1) i=u i)
    (mu : ∀ i,i<J+2 → nextColumns u (J+2) i=r3 i)
    (m3 : ∀ i,i<J+2 → nextColumns r3 (J+2) i=r2 i)
    (m2 : ∀ i,i<J+2 → nextColumns r2 (J+2) i=r1 i)
    (m1 : ∀ i,i<J+2 → nextColumns r1 (J+2) i=d i)
    (hx : wordPrefix x 7=[4,9,15,5,11,15,7])
    (xEighth : 7≤x 7)
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0])
    (selectedPort : d 4=13 → d 5=5 ∨ d 5=14) :
    False := by
  have propagated := seven_physical_steps_x_fifteen_seven
    J x w v u r3 r2 r1 d room ax aw av au a3 a2 a1 zx gw gv zu z3 z2 z1 mx mw mv mu m3 m2 m1 hx xEighth hw hv hu h3 h2 h1
  have selected := selectedPort propagated.1
  rcases selected with five | fourteen <;> omega

#print axioms seven_physical_steps_x_fifteen_seven
#print axioms selected_thirteen_port_x_fifteen_seven_impossible
end Direct196Overflow.SelectedXSeventhSevenPhysical

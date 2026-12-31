import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Direct196Overflow.SelectedCallerSixthResearch

/-! SOURCE_ONLY_UNCOMPILED. Exact physical seven-step propagation of selected100 sixth13. Existing growing emission is reused; actual-history attachment remains pending. -/
namespace Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.SelectedCallerSixthResearch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "selectedCallerGrowingEmission" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw⟩

theorem seven_physical_steps_force_ten_or_eleven
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 6≤J)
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
    (hx : wordPrefix x 6=[4,9,15,5,11,13])
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0]) :
    d 4=10 ∨ d 4=11 := by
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
  have x_5 : x 5=13 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hx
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
  have r3Low5 : carry r3 5=(r3 4+1)/10 := by
    change (r3 4+carry r3 4)/10=(r3 4+1)/10
    rw [r3Low4]
  have xFar6Bit : carry x (J-6)≤1 :=
    carry_bounded x J ax.2.2.1 (J-6) (by omega)
  have wFar6Bit : carry w (J-6)≤1 :=
    carry_bounded w J aw.2.2.1 (J-6) (by omega)
  have wFar5 : carry w (J-5)=(w 5+carry w (J-6))/10 := by
    have h := (folded_carry_transition w J 5 (by omega) aw.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have vFar6Bit : carry v ((J+1)-6)≤1 :=
    carry_bounded v (J+1) av.2.2.1 ((J+1)-6) (by omega)
  have vFar5 : carry v ((J+1)-5)=(v 5+carry v ((J+1)-6))/10 := by
    have h := (folded_carry_transition v (J+1) 5 (by omega) av.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have uFar6Bit : carry u ((J+2)-6)≤1 :=
    carry_bounded u (J+2) au.2.2.1 ((J+2)-6) (by omega)
  have uFar5 : carry u ((J+2)-5)=(u 5+carry u ((J+2)-6))/10 := by
    have h := (folded_carry_transition u (J+2) 5 (by omega) au.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have r3Far6Bit : carry r3 ((J+2)-6)≤1 :=
    carry_bounded r3 (J+2) a3.2.2.1 ((J+2)-6) (by omega)
  have r3Far5 : carry r3 ((J+2)-5)=(r3 5+carry r3 ((J+2)-6))/10 := by
    have h := (folded_carry_transition r3 (J+2) 5 (by omega) a3.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have r2Far6Bit : carry r2 ((J+2)-6)≤1 :=
    carry_bounded r2 (J+2) a2.2.2.1 ((J+2)-6) (by omega)
  have r2Far5 : carry r2 ((J+2)-5)=(r2 5+carry r2 ((J+2)-6))/10 := by
    have h := (folded_carry_transition r2 (J+2) 5 (by omega) a2.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have r1Far5Bit : carry r1 (J+2-5)≤1 :=
    carry_bounded r1 (J+2) a1.2.2.1 (J+2-5) (by omega)
  have xw := folded_emission_no_overflow x J 5 (by omega) ax.2.2.2.1 zx
  simp only [Nat.sub_sub,Nat.reduceAdd] at xw
  rw [mx 5 (by omega),x_5,xLow5] at xw
  have ur3f := folded_emission_no_overflow u (J+2) 4 (by omega) au.2.2.2.1 zu
  simp only [Nat.sub_sub,Nat.reduceAdd] at ur3f
  rw [mu 4 (by omega),u_4,uLow4,Nat.add_zero,uFar5] at ur3f
  have ur3s := folded_emission_no_overflow u (J+2) 5 (by omega) au.2.2.2.1 zu
  simp only [Nat.sub_sub,Nat.reduceAdd] at ur3s
  rw [mu 5 (by omega),uLow5] at ur3s
  have r3r2f := folded_emission_no_overflow r3 (J+2) 4 (by omega) a3.2.2.2.1 z3
  simp only [Nat.sub_sub,Nat.reduceAdd] at r3r2f
  rw [m3 4 (by omega),r3Low4,r3Far5] at r3r2f
  have r3r2s := folded_emission_no_overflow r3 (J+2) 5 (by omega) a3.2.2.2.1 z3
  simp only [Nat.sub_sub,Nat.reduceAdd] at r3r2s
  rw [m3 5 (by omega),r3Low5] at r3r2s
  have r2r1f := folded_emission_no_overflow r2 (J+2) 4 (by omega) a2.2.2.2.1 z2
  simp only [Nat.sub_sub,Nat.reduceAdd] at r2r1f
  rw [m2 4 (by omega),r2Low4,Nat.add_zero,r2Far5] at r2r1f
  have r1df := folded_emission_no_overflow r1 (J+2) 4 (by omega) a1.2.2.2.1 z1
  simp only [Nat.sub_sub,Nat.reduceAdd] at r1df
  rw [m1 4 (by omega),r1Low4,Nat.add_zero] at r1df
  have wv := selectedCallerGrowingEmission w J 5 aw (by decide) (by omega) gw
  rw [mw 5 (by omega),wLow5,Nat.add_zero,w_4,wFar5] at wv
  have vu := selectedCallerGrowingEmission v (J+1) 5 av (by decide) (by omega) gv
  rw [mv 5 (by omega),vLow5,Nat.add_zero,v_4,vFar5] at vu
  have scalar := selected_sixth_thirteen_scalar
    (w 5) (v 5) (u 5) (r3 5) (r2 5) (r3 4) (r2 4) (r1 4) (d 4)
    (carry x (J-6)) (carry w (J-6)) (carry v (J+1-6))
    (carry u (J+2-6)) (carry r3 (J+2-6)) (carry r2 (J+2-6))
    (carry r1 (J+2-5))
    xFar6Bit wFar6Bit vFar6Bit uFar6Bit r3Far6Bit r2Far6Bit r1Far5Bit
    xw wv vu ur3f ur3s r3r2f r3r2s r2r1f r1df
  rcases scalar with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,answer⟩
  exact answer

theorem selected_caller_sixth_thirteen_impossible
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 6≤J)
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
    (hx : wordPrefix x 6=[4,9,15,5,11,13])
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0])
    (selected : (4≤d 4 ∧ d 4≤9) ∨ (13≤d 4 ∧ d 4≤18)) : False := by
  have forced := seven_physical_steps_force_ten_or_eleven
    J x w v u r3 r2 r1 d room ax aw av au a3 a2 a1 zx gw gv zu z3 z2 z1 mx mw mv mu m3 m2 m1 hx hw hv hu h3 h2 h1
  omega

#print axioms seven_physical_steps_force_ten_or_eleven
#print axioms selected_caller_sixth_thirteen_impossible
end Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen

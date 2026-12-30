import P196.W20ScalarT240.Terminal76FifthThreeFiveSixAlgebra
import P196.W20ScalarT240.Terminal76FifthThreeSeventhActual
import P196.W20ScalarT240.Terminal76FifthThreeEarlyJoinAlgebra

/-! Actual five/six refinements retain the same cap, base, rows, and cuts. -/
namespace W20ScalarT240.Terminal76FifthThreeFiveSix
open ColumnNormalization ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport Terminal76FifthThreeReturn
open Terminal76FifthThreeSeventh Terminal76FifthThreeEarlyJoin
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem quotient_bound (v c : Nat) (hv : v≤18) (hc : c≤1) :
    (v+c)/10≤1 := by omega

private theorem prefix_values (q : List Nat) (x y : Nat)
    (h : q.take 6=[17,3,6,10,x,y]) :
    q.getD 4 0=x ∧ q.getD 5 0=y := by
  have hx : (q.take 6).getD 4 0=x := congrArg (fun p : List Nat => p.getD 4 0) h
  have hy : (q.take 6).getD 5 0=y := congrArg (fun p : List Nat => p.getD 5 0) h
  rw [take_getD q 6 4 (by decide)] at hx
  rw [take_getD q 6 5 (by decide)] at hy
  exact ⟨hx,hy⟩

private theorem phase1_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+1<240 := by omega

theorem caps_base_1736105_high_sixth_inlet
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (y : Nat) (hy : y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18)
    (hentry : (rows.getD base []).take 6=[17,3,6,10,5,y]) :
    highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=1 := by
  have yb : y≤18 := by rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨d,_d_actual,edge0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 6 (by decide) hw 5 (by decide)
  obtain ⟨h,h_actual,_edge1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw) 5 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have hh : h.val≤1 := Nat.le_of_lt_succ h.isLt
  let j := (rows.getD (base+1) []).getD 4 0
  have jEq : j=y%10+5+(y+d.val)/10 := by
    change (rows.getD (base+1) []).take 5=
      (step 0 ((rows.getD base []).take 6) d.val).take 5 at edge0
    rw [hentry] at edge0
    have eq := congrArg (fun q : List Nat => q.getD 4 0) edge0
    dsimp only at eq
    rw [take_getD (rows.getD (base+1) []) 5 4 (by decide),
      take_getD (step 0 [17,3,6,10,5,y] d.val) 5 4 (by decide),
      step0_last_low 5 y d.val (by decide) yb db] at eq
    exact eq
  have len := (caps_head_data width rows hc (base+1) (phase1_lt base hb)).source_length
  have ilt : 4<(rows.getD (base+1) []).length := by
    rw [len]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
  have rec := highCarryAt_eq (rows.getD (base+1) []) (scalarCarry (base+1)) 4 ilt
  change highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=
    (j+highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 5)/10 at rec
  have hEq : h.val=highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 5 := h_actual
  rw [←hEq] at rec
  exact rec.trans (five_early_inlet y d.val h.val j hy db hh jEq)

#print axioms caps_base_1736105_high_sixth_inlet

theorem caps_phase76_12043_next_five_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD ((base+80)%240) []).getD 4 0=5) :
    w=9 ∧ (z=10 ∨ z=11 ∨ z=14 ∨ z=15) ∧
    ((rows.getD ((base+80)%240) []).getD 5 0=9 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=15 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=16 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=17 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=18) ∧
    highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6=1 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=0 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=0 ∧
    highCarryAt (rows.getD (nextBase base+1) [])
      (scalarCarry (nextBase base+1)) 4=1 := by
  obtain ⟨a,b,c,e,t,r,u,s,v,k,x,y,ea,eb,ec,ee,cutA,cutB,cutC,cutE,
    hp,q77,q78,q79,qnext⟩ :=
    caps_phase76_12043_seventh_profile width rows hc base hb hw w z hentry
  rcases hp with ⟨wc,zb,ab,bb,cb,ebd,tb,rb,ub,sb,vb,kb,xb,yb,
    et,er,qt,eu,es,ev,ek,qv,ex,ey,hreturn⟩
  have values := prefix_values _ x y qnext
  have hx : x=5 := values.1.symm.trans hfive
  have qb := quotient_bound r b rb bb
  have qc := quotient_bound s c sb cb
  have qe := quotient_bound k e kb ebd
  obtain ⟨w9,qa1,qb0,t13,u6,v12,xEq⟩ := five_six_fixed_cells
    w ((z+a)/10) ((r+b)/10) ((s+c)/10) ((k+e)/10) t u v x
    qb qc qe et eu ev hreturn (Or.inl hx)
  have qe0 : (k+e)/10=0 :=
    (Nat.add_left_cancel (show 5+0=5+(k+e)/10 from hx.symm.trans xEq)).symm
  have formulas := five_six_last_formulas w z a b c e t r u s v k y
    w9 qa1 t13 u6 v12 sb cb er es ek ey
  have cover := five_late_cover z a b c e r s k y
    zb ab bb cb ebd sb qa1 qb0 formulas.1 formulas.2.1
    formulas.2.2.1 qe0 formulas.2.2.2
  have qnb : (rows.getD (nextBase base) []).take 6=[17,3,6,10,5,y] := by
    simpa only [hx] using qnext
  have inlet := caps_base_1736105_high_sixth_inlet width rows hc
    (nextBase base) (nextBase_allowed base hb)
    (Nat.le_trans (by decide : 6≤7) hw) y cover.2 qnb
  rw [values.2]
  exact ⟨w9,cover.1,cover.2,cutA.trans qa1,cutB.trans qb0,cutE.trans qe0,inlet⟩

#print axioms caps_phase76_12043_next_five_refined

theorem caps_phase76_12043_next_six_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hsix : (rows.getD ((base+80)%240) []).getD 4 0=6) :
    w=9 ∧ 9≤z ∧ z≠10 ∧
    (rows.getD ((base+80)%240) []).getD 5 0≤14 ∧
    highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6=1 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=0 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=1 := by
  obtain ⟨a,b,c,e,t,r,u,s,v,k,x,y,ea,eb,ec,ee,cutA,cutB,cutC,cutE,
    hp,q77,q78,q79,qnext⟩ :=
    caps_phase76_12043_seventh_profile width rows hc base hb hw w z hentry
  rcases hp with ⟨wc,zb,ab,bb,cb,ebd,tb,rb,ub,sb,vb,kb,xb,yb,
    et,er,qt,eu,es,ev,ek,qv,ex,ey,hreturn⟩
  have values := prefix_values _ x y qnext
  have hx : x=6 := values.1.symm.trans hsix
  have qb := quotient_bound r b rb bb
  have qc := quotient_bound s c sb cb
  have qe := quotient_bound k e kb ebd
  obtain ⟨w9,qa1,qb0,t13,u6,v12,xEq⟩ := five_six_fixed_cells
    w ((z+a)/10) ((r+b)/10) ((s+c)/10) ((k+e)/10) t u v x
    qb qc qe et eu ev hreturn (Or.inr hx)
  have qe1 : (k+e)/10=1 :=
    (Nat.add_left_cancel (show 5+1=5+(k+e)/10 from hx.symm.trans xEq)).symm
  have formulas := five_six_last_formulas w z a b c e t r u s v k y
    w9 qa1 t13 u6 v12 sb cb er es ek ey
  have cover := six_late_bounds z a b c e r s k y
    zb ab bb cb ebd sb qa1 qb0 formulas.1 formulas.2.1
    formulas.2.2.1 qe1 formulas.2.2.2
  rw [values.2]
  exact ⟨w9,cover.1,cover.2.1,cover.2.2,cutA.trans qa1,cutB.trans qb0,cutE.trans qe1⟩

#print axioms caps_phase76_12043_next_six_refined
end W20ScalarT240.Terminal76FifthThreeFiveSix

import Lean
import P196.W20ScalarT240.Terminal61FourteenEightHighSixthsAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightRefinedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixSmallClosedActual

namespace W20ScalarT240.Terminal61FourteenEightHighSixths
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196HighSixthsEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196HighSixthsEdge
elab "p196HighSixthsForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196HighSixthsForward
elab "p196HighSixthsValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196HighSixthsValue
elab "p196HighSixthsTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196HighSixthsTakeSucc

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2)
    (u r s t : Fin 19) (D A B C : Fin 2) (v : Fin 19) (E : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSixth.SixthProfile
    width rows base w x a b c d k u r s t D A B C
  source : r.val=7 ∨ r.val=8
  selected :
    (r.val=7 ∧ A.val=1 ∧ C.val=1 ∧ u.val=10 ∧
      (rows.getD (base+65) []).getD 4 0=6) ∨
    (r.val=8 ∧ A.val=0 ∧ u.val=11+C.val ∧
      (rows.getD (base+65) []).getD 4 0=7+C.val)
  q64wide : (rows.getD (base+64) []).take 7=[15,9,3,14,14,u.val,v.val]
  Ecut : E.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  image64 : (rows.getD (base+65) []).take 6=
    (step 64 [15,9,3,14,14,u.val,v.val] E.val).take 6
  sixth65 : (rows.getD (base+65) []).getD 5 0=
    (v.val+(u.val+1)/10)%10+(u.val+(v.val+E.val)/10)%10
  upper65 : (rows.getD (base+65) []).getD 5 0≤u.val

theorem profile_seven_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (p : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (source : (rows.getD (base+61) []).getD 5 0=7 ∨
      (rows.getD (base+61) []).getD 5 0=8) :
    ∃ r s t : Fin 19, ∃ A B C : Fin 2, ∃ v : Fin 19, ∃ E : Fin 2,
      ActualProfile width rows base w x a b c d k u r s t D A B C v E := by
  obtain ⟨r,s,t,A,B,C,six⟩ :=
    Terminal56SixSixteenSixteenTwoSixth.profile_sixth61_bounds
      width rows hc base hb w x a b c d k u D p
  have hsource : r.val=7 ∨ r.val=8 := by
    have same := six.rval
    omega
  have selected65 := Terminal61FourteenEightRefined.profile_fifth_values
    width rows hc base hb w x a b c d k u D p
  have future65 : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+(u.val+D.val)/10 := by
    simpa only [p.cut64] using p.fifth65
  have selected := seven_eight_ports r.val s.val t.val u.val
    ((rows.getD (base+65) []).getD 4 0) A.val B.val C.val D.val
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    hsource six.cut61 six.sixth62 six.sixth63 six.cut63 six.sixth64
    future65 selected65
  have Cb := C.isLt
  have ubounds : 10≤u.val ∧ u.val≤12 := by
    rcases selected with h | h <;> omega
  have hw7 : 7≤width := p.prior.width_seven
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  let v0 := (rows.getD (base+64) []).getD 6 0
  have wide64 : (rows.getD (base+64) []).take 7=[15,9,3,14,14,u.val,v0] := by
    calc
      _=(rows.getD (base+64) []).take 6 ++ [v0] :=
        take_succ_getD _ 6 (by rw [ports64.1]; omega)
      _=[15,9,3,14,14,u.val,v0] := congrArg (fun q : List Nat => q ++ [v0]) p.q64
  have vb : v0≤18 := ports64.2.2.1 v0
    (List.mem_of_mem_take (by rw [wide64]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have q64wide : (rows.getD (base+64) []).take 7=[15,9,3,14,14,u.val,v.val] := wide64
  obtain ⟨E,Ecut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+65) []).take 6=
    (step 64 ((rows.getD (base+64) []).take 7) E.val).take 6 at out64
  have image64 : (rows.getD (base+65) []).take 6=
      (step 64 [15,9,3,14,14,u.val,v.val] E.val).take 6 := by
    simpa only [q64wide] using out64
  have sixth65 : (rows.getD (base+65) []).getD 5 0=
      (v.val+(u.val+1)/10)%10+(u.val+(v.val+E.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image64).trans
      (moving64_sixth_image u.val v.val E.val)
  have upper65 : (rows.getD (base+65) []).getD 5 0≤u.val := by
    rw [sixth65]
    exact moving64_sixth_upper u.val v.val E.val ubounds.1 ubounds.2
      (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ E.isLt)
  exact ⟨r,s,t,A,B,C,v,E,{
    prior := six,
    source := hsource,
    selected := selected,
    q64wide := q64wide,
    Ecut := Ecut,
    image64 := image64,
    sixth65 := sixth65,
    upper65 := upper65 }⟩

theorem profile_sixth_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (prior : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (seven : (rows.getD (base+61) []).getD 5 0=7) : False := by
  obtain ⟨r,s,t,A,B,C,v,E,p⟩ := profile_seven_eight
    width rows hc base hb w x a b c d k u D prior (Or.inl seven)
  have rseven : r.val=7 := p.prior.rval.trans seven
  have selected : u.val=10 ∧ (rows.getD (base+65) []).getD 4 0=6 := by
    rcases p.selected with h | h <;> omega
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have hw7 := prior.prior.width_seven
  have entry65 : (rows.getD (base+65) []).take 5=[5,13,8,10,6] := by
    calc
      _=(rows.getD (base+65) []).take 4 ++ [(rows.getD (base+65) []).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports65.1]; omega)
      _=[5,13,8,10,6] := by rw [prior.q65four,selected.2]; rfl
  have upper : (rows.getD (base+65) []).getD 5 0≤11 := by
    have bound := p.upper65
    omega
  exact Terminal65ThirteenEightTenSixSmallClosed.caps_phase65_thirteen_eight_ten_six_small_excluded
    width rows hc base hb entry65 upper

theorem profile_sixth_eight_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (prior : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (eight : (rows.getD (base+61) []).getD 5 0=8) :
    ∃ C : Fin 2,
      C.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6 ∧
      u.val=11+C.val ∧
      (rows.getD (base+65) []).getD 4 0=7+C.val ∧
      (rows.getD (base+65) []).getD 5 0≤11+C.val := by
  obtain ⟨r,s,t,A,B,C,v,E,p⟩ := profile_seven_eight
    width rows hc base hb w x a b c d k u D prior (Or.inr eight)
  have reight : r.val=8 := p.prior.rval.trans eight
  have selected : u.val=11+C.val ∧
      (rows.getD (base+65) []).getD 4 0=7+C.val := by
    rcases p.selected with h | h <;> omega
  exact ⟨C,p.prior.Ccut,selected.1,selected.2,by
    have bound := p.upper65
    omega⟩

#print axioms profile_seven_eight
#print axioms profile_sixth_seven_excluded
#print axioms profile_sixth_eight_bounds
end W20ScalarT240.Terminal61FourteenEightHighSixths

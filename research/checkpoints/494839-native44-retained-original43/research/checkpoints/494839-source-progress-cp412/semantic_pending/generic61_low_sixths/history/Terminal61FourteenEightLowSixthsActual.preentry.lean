import Lean
import P196.W20ScalarT240.Terminal61FourteenEightLowSixthsAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightRefinedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixSmallClosedActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosedActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenHighActual

namespace W20ScalarT240.Terminal61FourteenEightLowSixths
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196LowSixthsEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196LowSixthsEdge
elab "p196LowSixthsForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196LowSixthsForward
elab "p196LowSixthsValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196LowSixthsValue
elab "p196LowSixthsTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196LowSixthsTakeSucc

elab "p196LowSixthsCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196LowSixthsCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2)
    (u r s t : Fin 19) (D A B C : Fin 2) (v : Fin 19) (E : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSixth.SixthProfile
    width rows base w x a b c d k u r s t D A B C
  source : r.val=1 ∨ r.val=5 ∨ r.val=6
  selected : 1≤u.val ∧ u.val≤3 ∧
    (rows.getD (base+65) []).getD 4 0=u.val+5 ∧
    (r.val=5 → A.val=1) ∧
    (r.val=6 → A.val=0 ∧ C.val=0 ∧ u.val=3)
  q64wide : (rows.getD (base+64) []).take 7=[15,9,3,14,14,u.val,v.val]
  Ecut : E.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  image64 : (rows.getD (base+65) []).take 6=
    (step 64 [15,9,3,14,14,u.val,v.val] E.val).take 6
  sixth65 : (rows.getD (base+65) []).getD 5 0=
    (v.val+(u.val+1)/10)%10+(u.val+(v.val+E.val)/10)%10
  upper65 : (rows.getD (base+65) []).getD 5 0≤10+u.val

theorem profile_one_five_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (p : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (source : (rows.getD (base+61) []).getD 5 0=1 ∨
      (rows.getD (base+61) []).getD 5 0=5 ∨
      (rows.getD (base+61) []).getD 5 0=6) :
    ∃ r s t : Fin 19, ∃ A B C : Fin 2, ∃ v : Fin 19, ∃ E : Fin 2,
      ActualProfile width rows base w x a b c d k u r s t D A B C v E := by
  obtain ⟨r,s,t,A,B,C,six⟩ :=
    Terminal56SixSixteenSixteenTwoSixth.profile_sixth61_bounds
      width rows hc base hb w x a b c d k u D p
  have hsource : r.val=1 ∨ r.val=5 ∨ r.val=6 := by
    have same := six.rval
    omega
  have selected65 := Terminal61FourteenEightRefined.profile_fifth_values
    width rows hc base hb w x a b c d k u D p
  have future65 : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+(u.val+D.val)/10 := by
    simpa only [p.cut64] using p.fifth65
  have selected := low_sixth_ports r.val s.val t.val u.val
    ((rows.getD (base+65) []).getD 4 0) A.val B.val C.val D.val
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    hsource six.sixth62 six.sixth63 six.cut63 six.sixth64
    future65 selected65
  have ubounds : 1≤u.val ∧ u.val≤3 := ⟨selected.1,selected.2.1⟩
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
  have upper65 : (rows.getD (base+65) []).getD 5 0≤10+u.val := by
    rw [sixth65]
    exact moving64_sixth_upper u.val v.val E.val ubounds.2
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

structure RefinedProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2)
    (u r s t : Fin 19) (D A B C : Fin 2) (v : Fin 19) (E E65 : Fin 2) : Prop where
  prior : ActualProfile width rows base w x a b c d k u r s t D A B C v E
  high_prior : ∃ B65 C65 D65 : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base
      (7 : Fin 19) (1 : Fin 2) B65 C65 D65
  source_one_five : r.val=1 ∨ r.val=5
  u_two : u.val=2
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,7]
  q65wide : (rows.getD (base+65) []).take 6=
    [5,13,8,10,7,(rows.getD (base+65) []).getD 5 0]
  E65cut : E65.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  image65 : (rows.getD (base+66) []).take 6=
    (step 65 [5,13,8,10,7,(rows.getD (base+65) []).getD 5 0] E65.val).take 6
  cut65_five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1
  carry65 : ((rows.getD (base+65) []).getD 5 0+E65.val)/10=1
  lower65 : 9≤(rows.getD (base+65) []).getD 5 0
  upper65 : (rows.getD (base+65) []).getD 5 0≤12

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (old : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (source : (rows.getD (base+61) []).getD 5 0=1 ∨
      (rows.getD (base+61) []).getD 5 0=5 ∨
      (rows.getD (base+61) []).getD 5 0=6) :
    ∃ r s t : Fin 19, ∃ A B C : Fin 2, ∃ v : Fin 19, ∃ E E65 : Fin 2,
      RefinedProfile width rows base w x a b c d k u r s t D A B C v E E65 := by
  obtain ⟨r,s,t,A,B,C,v,E,p⟩ := profile_one_five_six
    width rows hc base hb w x a b c d k u D old source
  have hw7 := old.prior.width_seven
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have q65five : (rows.getD (base+65) []).take 5=[5,13,8,10,u.val+5] := by
    calc
      _=(rows.getD (base+65) []).take 4 ++ [(rows.getD (base+65) []).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports65.1]; omega)
      _=[5,13,8,10,u.val+5] := by
        rw [old.q65four,p.selected.2.2.1]
        rfl
  have q65six : (rows.getD (base+65) []).take 6=
      [5,13,8,10,u.val+5,(rows.getD (base+65) []).getD 5 0] := by
    calc
      _=(rows.getD (base+65) []).take 5 ++ [(rows.getD (base+65) []).getD 5 0] :=
        take_succ_getD _ 5 (by rw [ports65.1]; omega)
      _=[5,13,8,10,u.val+5,(rows.getD (base+65) []).getD 5 0] :=
        congrArg (fun q : List Nat => q ++ [(rows.getD (base+65) []).getD 5 0]) q65five
  by_cases uone : u.val=1
  · have entry : (rows.getD (base+65) []).take 5=[5,13,8,10,6] := by
      simpa only [uone] using q65five
    have upper : (rows.getD (base+65) []).getD 5 0≤11 := by
      have bound := p.upper65
      omega
    exact False.elim
      (Terminal65ThirteenEightTenSixSmallClosed.caps_phase65_thirteen_eight_ten_six_small_excluded
        width rows hc base hb entry upper)
  · by_cases uthree : u.val=3
    · have entry : (rows.getD (base+65) []).take 6=
          [5,13,8,10,8,(rows.getD (base+65) []).getD 5 0] := by
        simpa only [uthree] using q65six
      have upper : (rows.getD (base+65) []).getD 5 0≤13 := by
        have bound := p.upper65
        omega
      exact False.elim
        (Terminal65ThirteenEightTenEightSmallClosed.caps_phase65_thirteen_eight_ten_eight_small_excluded
          width rows hc base hb ((rows.getD (base+65) []).getD 5 0) upper entry)
    · have utwo : u.val=2 := by
        have lower := p.selected.1
        have upper := p.selected.2.1
        omega
      have one_five : r.val=1 ∨ r.val=5 := by
        have oldSource := p.source
        have six := p.selected.2.2.2.2
        omega
      have entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7] := by
        simpa only [utwo] using q65five
      have wide : (rows.getD (base+65) []).take 6=
          [5,13,8,10,7,(rows.getD (base+65) []).getD 5 0] := by
        simpa only [utwo] using q65six
      obtain ⟨B65,C65,D65,high⟩ :=
        Terminal65ThirteenEightTenSevenHigh.caps_phase65_thirteen_eight_ten_seven_high_profile
          width rows hc base hb entry
      have cut65_five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 :=
        high.acut.symm
      obtain ⟨E65,E65cut,out65⟩ := actual_forward width rows hc base hb
        65 (by decide) 6 (by decide) (by omega) 6 (by decide)
      change (rows.getD (base+66) []).take 6=
        (step 65 ((rows.getD (base+65) []).take 6) E65.val).take 6 at out65
      have image65 : (rows.getD (base+66) []).take 6=
          (step 65 [5,13,8,10,7,(rows.getD (base+65) []).getD 5 0] E65.val).take 6 := by
        simpa only [wide] using out65
      have rec65 := actual_cut width rows hc (base+65) (by omega)
        5 (by omega) _ wide E65 E65cut
      have carry65 : ((rows.getD (base+65) []).getD 5 0+E65.val)/10=1 :=
        rec65.symm.trans cut65_five
      have lower65 : 9≤(rows.getD (base+65) []).getD 5 0 := by
        have eb := E65.isLt
        omega
      have upper65 : (rows.getD (base+65) []).getD 5 0≤12 := by
        have bound := p.upper65
        omega
      exact ⟨r,s,t,A,B,C,v,E,E65,{
        prior := p, high_prior := ⟨B65,C65,D65,high⟩,
        source_one_five := one_five, u_two := utwo,
        q65 := entry, q65wide := wide, E65cut := E65cut, image65 := image65,
        cut65_five := cut65_five, carry65 := carry65,
        lower65 := lower65, upper65 := upper65 }⟩

theorem profile_sixth_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (old : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (six : (rows.getD (base+61) []).getD 5 0=6) : False := by
  obtain ⟨r,s,t,A,B,C,v,E,E65,p⟩ := profile_refined
    width rows hc base hb w x a b c d k u D old (Or.inr (Or.inr six))
  have same := p.prior.prior.rval.trans six
  have values := p.source_one_five
  omega

#print axioms profile_one_five_six
#print axioms profile_refined
#print axioms profile_sixth_six_excluded
end W20ScalarT240.Terminal61FourteenEightLowSixths

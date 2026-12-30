import Lean
import P196.W20ScalarT240.Terminal73ThirdLowerAlgebra
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.LatePrefixTransport

namespace W20ScalarT240.Terminal73ThirdLower
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196LateLowerEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_edge)
elab "p196LateLowerTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_succ_getD)
elab "p196LateLowerCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_cut)

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_cut := p196LateLowerCut

theorem late_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs0 : 53≤s) (hs1 : s≤78)
    (k : Nat) (hk : 0<k) (hw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        (step s ((rows.getD (base+s) []).take k) a.val).take r := by
  have he := LatePrefixTransport.caps_late_partial_edge
    width rows hc base hb s hs0 hs1 k hk hw
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := ActualPrefixForward.partial_edge_forward s _ _ inward he
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [step,List.take_take,Nat.min_eq_left hr] using cropped

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ z72 : Fin 19, ∃ d72 a73 b74 c75 e76 : Fin 2,
    Terminal73PairFrom72.ActualProfile rows base z72 d72 a73 b74 c75 e76
  width_three : 3≤width
  zval : z.val=(rows.getD (base+73) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 3
  bcut : b.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 3
  ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3
  q73 : (rows.getD (base+73) []).take 3=[11,12,z.val]
  q74 : (rows.getD (base+74) []).take 3=row74 z a
  q75 : (rows.getD (base+75) []).take 3=row75 z a b
  cut73two : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 2=1
  cut75two : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1
  lower : 11≤z.val

theorem caps_phase73_third_lower_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ z : Fin 19, ∃ a b c : Fin 2, ActualProfile width rows base z a b c := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨z72,d72,a73,b74,c75,e76,prior⟩ :=
    Terminal73PairFrom72.caps_phase73_pair_profile width rows hc base hb
  have pair73 : (rows.getD (base+73) []).take 2=[11,12] :=
    prior.q73.trans prior.selected.1
  have high73 : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 2=1 :=
    prior.acut.symm.trans prior.selected.2.2.2.2.2.1
  have high75 : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1 :=
    prior.ccut.symm.trans prior.selected.2.2.2.2.2.2
  have ht73 : base+73<240 := by omega
  have ht75 : base+75<240 := by omega
  have ports73 := edge_ports width (base+73) _ _ (actual_edge width rows hc _ ht73)
  let z0 := (rows.getD (base+73) []).getD 2 0
  have raw73 : (rows.getD (base+73) []).take 3=[11,12,z0] := by
    calc
      _ = (rows.getD (base+73) []).take 2 ++ [z0] :=
        take_succ_getD _ 2 (by rw [ports73.1]; omega)
      _ = [11,12,z0] := by rw [pair73]; rfl
  have zb : z0≤18 := ports73.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q73 : (rows.getD (base+73) []).take 3=[11,12,z.val] := raw73
  obtain ⟨a,acut,out73⟩ := late_forward width rows hc base hb
    73 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q74 : (rows.getD (base+74) []).take 3=row74 z a := by
    simpa only [q73,row74] using out73
  obtain ⟨b,bcut,out74⟩ := late_forward width rows hc base hb
    74 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q75 : (rows.getD (base+75) []).take 3=row75 z a b := by
    simpa only [q74,row75] using out74
  have ports75 := edge_ports width (base+75) _ _ (actual_edge width rows hc _ ht75)
  let c0 := highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3
  have cb : c0≤1 := ports75.2.2.2.2.1 3
  let c : Fin 2 := ⟨c0,Nat.lt_succ_of_le cb⟩
  have ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3 := rfl
  have rec73 := actual_cut width rows hc (base+73) ht73 2 hw3 _ q73 a acut
  have rec75 := actual_cut width rows hc (base+75) ht75 2 hw3 _ q75 c ccut
  have first : (z.val+a.val)/10=1 := rec73.symm.trans high73
  have third : ((row75 z a b).getD 2 0+c.val)/10=1 := rec75.symm.trans high75
  have lower := third_lower z a b c first third
  exact ⟨z,a,b,c,{
    prior := ⟨z72,d72,a73,b74,c75,e76,prior⟩
    width_three := hw3
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    q73 := q73
    q74 := q74
    q75 := q75
    cut73two := high73
    cut75two := high75
    lower := lower }⟩

theorem caps_phase73_third_at_least_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    11≤(rows.getD (base+73) []).getD 2 0 := by
  obtain ⟨z,a,b,c,p⟩ := caps_phase73_third_lower_profile width rows hc base hb
  simpa only [p.zval] using p.lower

#print axioms late_forward
#print axioms caps_phase73_third_lower_profile
#print axioms caps_phase73_third_at_least_eleven
end W20ScalarT240.Terminal73ThirdLower

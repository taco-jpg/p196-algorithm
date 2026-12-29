import Lean
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixPortsAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
import P196.W20ScalarT240.Terminal69OneFourthRefinedActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSixPorts
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p19665SixPortsValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
    `W20ScalarT240.Terminal65ThirteenEightTenFifth.take_value)
private abbrev take_value := p19665SixPortsValue

elab "p19665SixPortsCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
    `W20ScalarT240.Terminal65ThirteenEightTenFifth.actual_cut)
private abbrev actual_cut := p19665SixPortsCut

elab "p19665SixPortsPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
    `W20ScalarT240.Terminal65ThirteenEightTenFifth.phase_lt)
private abbrev phase_lt := p19665SixPortsPhase

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

def FuturePorts (a c d z : Nat) : Prop :=
  (a=0 ∧ c=0 ∧ d=1 ∧ z∈[15,16]) ∨
    (a=0 ∧ c=1 ∧ z∈[11,12]) ∨
    (a=1 ∧ c=0 ∧ z∈[13,15,16])

private theorem future_projection (a c d z : Nat)
    (ports : Ports a c d)
    (later : Terminal69OneFourthRefined.Selected (2*a+c) z) :
    FuturePorts a c d z := by
  simp only [Ports] at ports
  simp only [Terminal69OneFourthRefined.Selected,List.mem_cons,List.not_mem_nil,or_false] at later
  simp only [FuturePorts,List.mem_cons,List.not_mem_nil,or_false]
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base w a b c d
  future69 : Terminal69OneFourthRefined.ActualProfile rows base
  width_five : 5≤width
  q65 : (Q rows base 65).take 5=[5,13,8,10,6]
  q66 : (Q rows base 66).take 5=[11,6,18,0,13+H rows base 65 5]
  q67 : (Q rows base 67).take 5=[11,8,15,9,4+H rows base 65 5]
  q68 : (Q rows base 68).take 5=
    [3,18,10,9,9+2*H rows base 65 5+H rows base 67 5]
  q69 : (Q rows base 69).take 4=[12,10,1,2*H rows base 65 5+H rows base 67 5]
  cut67_four : H rows base 67 4=0
  cut68_four : H rows base 68 4=1
  cut69_three : H rows base 69 3=0
  cut71_three : H rows base 71 3=0
  gate68 : (9+2*H rows base 65 5+H rows base 67 5+H rows base 68 5)/10=1
  carry_sum : H rows base 65 5+H rows base 67 5≤1
  source_ports : Ports (H rows base 65 5) (H rows base 67 5) (H rows base 68 5)
  later_ports : FuturePorts (H rows base 65 5) (H rows base 67 5) (H rows base 68 5)
    (X rows base 73 2)

theorem caps_phase65_thirteen_eight_ten_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    ActualProfile width rows base := by
  have entry4 : (Q rows base 65).take 4=[5,13,8,10] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
      using congrArg (List.take 4) entry
  obtain ⟨w,a,b,c,d,prior⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have wSix : w=(6 : Fin 19) := Fin.ext
    (prior.wval.trans (take_value _ _ 5 4 (by decide) entry))
  have rows_fixed := literal_rows a b c d
  have q66 : (Q rows base 66).take 5=[11,6,18,0,13+a.val] := by
    calc
      _ = Terminal65ThirteenEightTenFifth.row66 6 a := by
        simpa only [wSix] using prior.q66
      _ = [11,6,18,0,13+a.val] := rows_fixed.1
  have q67 : (Q rows base 67).take 5=[11,8,15,9,4+a.val] := by
    calc
      _ = Terminal65ThirteenEightTenFifth.row67 6 a b := by
        simpa only [wSix] using prior.q67
      _ = [11,8,15,9,4+a.val] := rows_fixed.2.1
  have q68 : (Q rows base 68).take 5=[3,18,10,9,9+2*a.val+c.val] := by
    calc
      _ = Terminal65ThirteenEightTenFifth.row68 6 a b c := by
        simpa only [wSix] using prior.q68
      _ = [3,18,10,9,9+2*a.val+c.val] := rows_fixed.2.2.1
  obtain ⟨v,A,B,C,D,old⟩ := prior.prior
  have cut67 : H rows base 67 4=0 := old.trace.ccut.symm.trans old.selected.2.1
  have cut68 : H rows base 68 4=1 := old.trace.dcut.symm.trans old.selected.2.2.1
  have hw5 := caps_width_five width rows hc
  have gate : (9+2*a.val+c.val+d.val)/10=1 :=
    (actual_cut width rows hc (base+68) (phase_lt base 68 hb (by decide))
      4 hw5 _ q68 d prior.dcut).symm.trans cut68
  have q69 : (Q rows base 69).take 4=[12,10,1,2*a.val+c.val] := by
    calc
      _ = Terminal65ThirteenEightTenFifth.row69 6 a b c d := by
        simpa only [wSix] using prior.q69
      _ = [12,10,1,2*a.val+c.val] := rows_fixed.2.2.2 gate
  have entry69 : (Q rows base 69).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) q69
  have future := Terminal69OneFourthRefined.caps_phase69_one_fourth_refined_profile
    width rows hc base hb entry69
  have value69 : X rows base 69 3=2*a.val+c.val :=
    take_value _ _ 4 3 (by decide) q69
  have ha := Nat.le_of_lt_succ a.isLt
  have hc1 := Nat.le_of_lt_succ c.isLt
  have hd := Nat.le_of_lt_succ d.isLt
  have sum : a.val+c.val≤1 := by
    have allowed := future.fourth69
    simp only [value69,List.mem_cons,List.not_mem_nil,or_false] at allowed
    omega
  have ports := carry_ports a.val c.val d.val ha hc1 hd sum gate
  have later : Terminal69OneFourthRefined.Selected (2*a.val+c.val)
      (X rows base 73 2) := by
    simpa only [value69] using future.selected
  have correlated := future_projection a.val c.val d.val _ ports later
  exact {
    prior := ⟨w,a,b,c,d,prior⟩
    future69 := future
    width_five := hw5
    q65 := entry
    q66 := by simpa only [prior.acut] using q66
    q67 := by simpa only [prior.acut] using q67
    q68 := by simpa only [prior.acut,prior.ccut] using q68
    q69 := by simpa only [prior.acut,prior.ccut] using q69
    cut67_four := cut67
    cut68_four := cut68
    cut69_three := old.cut69_zero
    cut71_three := old.cut71_zero
    gate68 := by simpa only [prior.acut,prior.ccut,prior.dcut] using gate
    carry_sum := by simpa only [prior.acut,prior.ccut] using sum
    source_ports := by simpa only [prior.acut,prior.ccut,prior.dcut] using ports
    later_ports := by simpa only [prior.acut,prior.ccut,prior.dcut] using correlated }

theorem caps_phase65_thirteen_eight_ten_six_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    H rows base 65 5+H rows base 67 5≤1 ∧
    Ports (H rows base 65 5) (H rows base 67 5) (H rows base 68 5) := by
  have p := caps_phase65_thirteen_eight_ten_six_profile width rows hc base hb entry
  exact ⟨p.carry_sum,p.source_ports⟩

theorem caps_phase65_thirteen_eight_ten_six_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    FuturePorts (H rows base 65 5) (H rows base 67 5) (H rows base 68 5)
      (X rows base 73 2) :=
  (caps_phase65_thirteen_eight_ten_six_profile width rows hc base hb entry).later_ports

#print axioms caps_phase65_thirteen_eight_ten_six_profile
#print axioms caps_phase65_thirteen_eight_ten_six_ports
#print axioms caps_phase65_thirteen_eight_ten_six_future

end W20ScalarT240.Terminal65ThirteenEightTenSixPorts

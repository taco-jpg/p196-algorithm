import Lean
import P196.W20ScalarT240.Terminal69OneTwoNoSixteenAlgebra
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73SixteenFourthPortsActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal69OneTwoNoSixteen
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
elab "p19669TwoNoSixteenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_forward)
private abbrev actual_forward := p19669TwoNoSixteenForward

private theorem two_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2])
    (sixteen : (rows.getD (base+73) []).getD 2 0=16) : False := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) hw5
  have head69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  obtain ⟨v,A,B,C,D,prior⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb head69
  have vtwo : v=(2 : Fin 19) :=
    Fin.ext (prior.wval.trans (take_value _ _ 4 3 (by decide) entry))
  subst v
  have target : (Terminal69OneFourth.row73 2 A B C D).getD 2 0=16 :=
    (take_value _ _ 3 2 (by decide) prior.q73).symm.trans sixteen
  have q72 : (rows.getD (base+72) []).take 4=[7,13,8,17] :=
    prior.q72.trans (two_prefix A B C D target)
  have pair73 := Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have entry73 : (rows.getD (base+73) []).take 3=[11,12,16] := by
    rw [take_succ_getD _ 2 (by rw [ports73.1]; omega),pair73,sixteen]
    rfl
  obtain ⟨w73,a73,b74,c75,d76,e77,f78,g79,future73⟩ :=
    Terminal73SixteenFourthPorts.caps_phase73_sixteen_fourth_profile
      width rows hc base hb entry73
  have eighteen : (rows.getD (base+73) []).getD 3 0=18 :=
    future73.wval.symm.trans future73.selected.1
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  let r0 := (rows.getD (base+72) []).getD 4 0
  have raw72 : (rows.getD (base+72) []).take 5=[7,13,8,17,r0] := by
    rw [take_succ_getD _ 4 (by rw [ports72.1]; omega),q72]
    rfl
  have rb : r0≤18 := ports72.2.2.1 r0
    (List.mem_of_mem_take (by rw [raw72]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q72five : (rows.getD (base+72) []).take 5=[7,13,8,17,r.val] := raw72
  obtain ⟨a72,cut72,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) a72.val).take 4 at out72
  rw [q72five] at out72
  have modelPoint :
      ((step 72 [7,13,8,17,r.val] a72.val).take 4).getD 3 0=
        (step 72 [7,13,8,17,r.val] a72.val).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) rfl).symm
  have actualPoint :
      (rows.getD (base+73) []).getD 3 0=
        (step 72 [7,13,8,17,r.val] a72.val).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) out72).trans modelPoint
  have upper := fourth_bound r.val a72.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ a72.isLt)
  rw [actualPoint] at eighteen
  omega

theorem caps_phase69_one_two_third73_ne_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2]) :
    (rows.getD (base+73) []).getD 2 0≠16 := by
  intro sixteen
  exact two_sixteen_excluded width rows hc base hb entry sixteen

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ v : Fin 19, ∃ a b c d : Fin 2,
    Terminal69OneFourth.ActualProfile rows base v a b c d
  entry69 : (rows.getD (base+69) []).take 4=[12,10,1,2]
  third73 : (rows.getD (base+73) []).getD 2 0∈[13,15]

theorem caps_phase69_one_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2]) :
    ActualProfile rows base := by
  have head69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  obtain ⟨v,A,B,C,D,prior⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb head69
  have vtwo : v=(2 : Fin 19) :=
    Fin.ext (prior.wval.trans (take_value _ _ 4 3 (by decide) entry))
  subst v
  have selected := prior.selected
  have value := take_value _ _ 3 2 (by decide) prior.q73
  rw [←value] at selected
  have noFourteen := Terminal73FourteenClosed.caps_phase73_third_ne_fourteen width rows hc base hb
  have noSixteen := caps_phase69_one_two_third73_ne_sixteen width rows hc base hb entry
  have values : (rows.getD (base+73) []).getD 2 0∈[13,15] := by
    simp only [Terminal69OneFourth.Selected,List.mem_cons,List.not_mem_nil,or_false] at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨⟨2,A,B,C,D,prior⟩,entry,values⟩

theorem caps_phase69_one_two_third73_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2]) :
    (rows.getD (base+73) []).getD 2 0∈[13,15] :=
  (caps_phase69_one_two_profile width rows hc base hb entry).third73

#print axioms caps_phase69_one_two_third73_ne_sixteen
#print axioms caps_phase69_one_two_profile
#print axioms caps_phase69_one_two_third73_values
end W20ScalarT240.Terminal69OneTwoNoSixteen

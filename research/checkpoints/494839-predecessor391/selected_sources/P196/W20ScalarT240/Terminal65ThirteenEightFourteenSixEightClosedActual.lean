import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosedAlgebra
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyFiveSixEightTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
private abbrev take_value := p196SixtyFiveSixEightTakeValue
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

theorem caps_phase65_thirteen_eight_fourteen_six_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,8]) : False := by
  have ht65 : base+65<240 := by omega
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) ht65)
  have hw6 : 6≤width := by
    have sizes := congrArg List.length entry
    simp only [List.length_take,List.length_cons,List.length_nil] at sizes
    rw [ports65.1] at sizes
    omega
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨a65,cut65six,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q66 : (rows.getD (base+66) []).take 6=row66 a65 := by
    simpa only [entry,row66] using out65
  obtain ⟨b66,cut66six,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q67 : (rows.getD (base+67) []).take 6=row67 a65 b66 := by
    simpa only [q66,row67] using out66
  obtain ⟨c67,cut67six,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q68 : (rows.getD (base+68) []).take 6=row68 a65 b66 c67 := by
    simpa only [q67,row68] using out67
  obtain ⟨d68,cut68six,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have q69 : (rows.getD (base+69) []).take 5=row69 a65 b66 c67 d68 := by
    simpa only [q68,row69] using out68
  have early := early_profile a65 b66 c67 d68
  have q69literal :
      (rows.getD (base+69) []).take 5=[12,10,1,1,5+2*a65.val+c67.val] :=
    q69.trans early.1
  have q69three : (rows.getD (base+69) []).take 3=[12,10,1] := by
    have cropped := congrArg (List.take 3) q69literal
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)] using cropped
  obtain ⟨e69,cut69five,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have rec69 := actual_cut width rows hc (base+69) (by omega) 4 hw5
    [12,10,1,1,5+2*a65.val+c67.val] q69literal e69 cut69five
  change highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4=
    (5+2*a65.val+c67.val+e69.val)/10 at rec69
  have cut69four :
      highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4=0 := by
    have he := e69.isLt
    omega
  obtain ⟨w,a,b,c,d,prior⟩ := Terminal69OneFourth.caps_phase69_one_fourth_profile
    width rows hc base hb q69three
  have wval : w.val=1 := prior.wval.trans
    (take_value (rows.getD (base+69) []) [12,10,1,1,5+2*a65.val+c67.val]
      5 3 (by decide) q69literal)
  have aval : a.val=0 := prior.acut.trans cut69four
  have weq : w=(1 : Fin 19) := Fin.ext wval
  have aeq : a=(0 : Fin 2) := Fin.ext aval
  have model_upper : (Terminal69OneFourth.row73 w a b c d).getD 2 0≤10 := by
    rw [weq,aeq]
    exact one_fourth_zero b c d
  have upper : (rows.getD (base+73) []).getD 2 0≤10 := by
    rw [take_value (rows.getD (base+73) [])
      (Terminal69OneFourth.row73 w a b c d) 3 2 (by decide) prior.q73]
    exact model_upper
  have lower := Terminal73ThirdLower.caps_phase73_third_at_least_eleven
    width rows hc base hb
  omega

#print axioms caps_phase65_thirteen_eight_fourteen_six_eight_excluded
end W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosed

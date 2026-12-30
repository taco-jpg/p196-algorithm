import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosedAlgebra
import P196.W20ScalarT240.Terminal73ThirdLowerActual

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyFiveSixSevenTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
private abbrev take_value := p196SixtyFiveSixSevenTakeValue
private abbrev actual_edge := p196LateLowerEdge

theorem caps_phase65_thirteen_eight_fourteen_six_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7]) : False := by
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
  let w : Fin 19 := ⟨(row69 a65 b66 c67 d68).getD 4 0,
    Nat.lt_of_le_of_lt early.2.2 (by decide : 4<19)⟩
  have wlower : 1≤w.val := early.2.1
  have wupper : w.val≤4 := early.2.2
  have q69literal : (rows.getD (base+69) []).take 5=[12,10,1,1,w.val] :=
    q69.trans early.1
  have wval : w.val=(rows.getD (base+69) []).getD 4 0 :=
    (take_value (rows.getD (base+69) []) [12,10,1,1,w.val] 5 4
      (by decide) q69literal).symm
  obtain ⟨e69,cut69five,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q70 : (rows.getD (base+70) []).take 5=row70 w e69 := by
    simpa only [q69literal,row70] using out69
  obtain ⟨f70,cut70five,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q71 : (rows.getD (base+71) []).take 5=row71 w e69 f70 := by
    simpa only [q70,row71] using out70
  obtain ⟨g71,cut71five,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q72 : (rows.getD (base+72) []).take 5=row72 w e69 f70 g71 := by
    simpa only [q71,row72] using out71
  obtain ⟨h72,cut72five,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q73 : (rows.getD (base+73) []).take 4=row73 w e69 f70 g71 h72 := by
    simpa only [q72,row73] using out72
  have upper : (rows.getD (base+73) []).getD 2 0≤10 := by
    rw [take_value (rows.getD (base+73) []) (row73 w e69 f70 g71 h72)
      4 2 (by decide) q73]
    exact late_third w e69 f70 g71 h72 wlower wupper
  have lower := Terminal73ThirdLower.caps_phase73_third_at_least_eleven
    width rows hc base hb
  omega

#print axioms caps_phase65_thirteen_eight_fourteen_six_seven_excluded
end W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosed

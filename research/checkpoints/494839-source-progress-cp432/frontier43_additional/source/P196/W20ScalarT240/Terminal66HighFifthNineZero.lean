import Lean
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal66HighFifthNineZero
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtySixNineEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196SixtySixNineEdge
elab "p196SixtySixNineValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196SixtySixNineValue

theorem caps_phase66_high_fifth_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (hw : 10≤w.val)
    (entry : (rows.getD (base+66) []).take 6=[11,6,18,0,w.val,9])
    (cut66 : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6=0)
    (cut67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=0) : False := by
  have next65 : (base+65+1)%240=base+66 := by omega
  have next66 : (base+66+1)%240=base+67 := by omega
  have edge66 : edgeB width (base+66)
      (rows.getD (base+66) []) (rows.getD (base+67) [])=true := by
    simpa only [next66] using actual_edge width rows hc (base+66) (by omega)
  have edge65 : edgeB width (base+66-1)
      (rows.getD (base+65) []) (rows.getD (base+66) [])=true := by
    have time : base+66-1=base+65 := by omega
    rw [time]
    simpa only [next65] using actual_edge width rows hc (base+65) (by omega)
  have ports := edge_ports width (base+66) _ _ edge66
  have size := congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil,ports.1] at size
  have hw6 : 6≤width := by omega
  have index4 : 4<(rows.getD (base+66) []).length := by rw [ports.1]; omega
  have index5 : 5<(rows.getD (base+66) []).length := by rw [ports.1]; omega
  have value4 : (rows.getD (base+66) []).getD 4 0=w.val :=
    take_value _ _ 6 4 (by decide) entry
  have value5 : (rows.getD (base+66) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry
  have bound4 : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 4≤1 := ports.2.2.2.1 4
  have low5 := lowCarryAt_succ (rows.getD (base+66) [])
    (leftLow (base+66) (cut (base+66))) 4 index4
  have low6 := lowCarryAt_succ (rows.getD (base+66) [])
    (leftLow (base+66) (cut (base+66))) 5 index5
  rw [value4] at low5
  rw [value5] at low6
  have wbound := w.isLt
  have low : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 6=1 := by
    have quotient (n z : Nat) (lower : 10≤n) (upper : n≤18) (hz : z≤1) :
        (n+z)/10=1 := by omega
    have five : lowCarryAt (rows.getD (base+66) [])
        (leftLow (base+66) (cut (base+66))) 5=1 :=
      low5.trans (quotient w.val _ hw (Nat.le_of_lt_succ wbound) bound4)
    simpa only [five] using low6
  have previous : highDigitAt (rows.getD (base+66) [])
      (scalarCarry (base+66)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index5,value5,cut66]
  have clock65 : clock (base+66-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance65 : advance (base+66-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock66 : clock (base+66)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance66 : advance (base+66)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+66)
    (rows.getD (base+65) []) (rows.getD (base+66) []) (rows.getD (base+67) [])
    edge65 edge66 clock65 advance65 clock66 advance66 6 (by decide) hw6
    low cut66 (by simpa only [next66] using cut67) previous

theorem caps_phase66_sixteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+66) []).take 6=[11,6,18,0,16,9])
    (cut66 : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6=0)
    (cut67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=0) : False :=
  caps_phase66_high_fifth_nine_zero_excluded
    width rows hc base hb (16 : Fin 19) (by decide) entry cut66 cut67

#print axioms caps_phase66_high_fifth_nine_zero_excluded
#print axioms caps_phase66_sixteen_nine_zero_excluded
end W20ScalarT240.Terminal66HighFifthNineZero

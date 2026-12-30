import P196.W20ScalarT240.Terminal69OneTwoSmallPositiveActual
import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedActual
import P196.W20ScalarT240.Terminal73FifteenFourthPortsActual

namespace W20ScalarT240.Terminal69OneTwoSmallPositiveClosed
open ColumnNormalization Terminal69OneTwoSmallPositive
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc

theorem caps_phase69_one_two_small_positive_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2])
    (range : 1≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤10) : False := by
  have ports := caps_phase69_one_two_small_positive_ports
    width rows hc base hb entry range
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have pair := Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
  have edge73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  rcases ports with ⟨third13,fourths⟩ | ⟨third15,fourths⟩
  · have entry13 : (rows.getD (base+73) []).take 3=[11,12,13] := by
      rw [take_succ_getD _ 2 (by rw [edge73.1]; omega),pair,third13] <;> rfl
    exact Terminal73ThirteenSelectedClosed.caps_phase73_thirteen_selected_excluded
      width rows hc base hb entry13 fourths
  · have entry15 : (rows.getD (base+73) []).take 3=[11,12,15] := by
      rw [take_succ_getD _ 2 (by rw [edge73.1]; omega),pair,third15] <;> rfl
    have future := Terminal73FifteenFourthPorts.caps_phase73_fifteen_fourth_ports
      width rows hc base hb entry15
    unfold Terminal73FifteenFourthPorts.Ports at future
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fourths
    omega

#print axioms caps_phase69_one_two_small_positive_excluded
end W20ScalarT240.Terminal69OneTwoSmallPositiveClosed

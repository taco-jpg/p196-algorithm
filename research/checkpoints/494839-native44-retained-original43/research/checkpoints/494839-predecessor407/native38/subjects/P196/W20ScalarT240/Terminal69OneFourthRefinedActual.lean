import P196.W20ScalarT240.Terminal73SeventeenEighteenClosedActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual
import P196.W20ScalarT240.Terminal69OneFourthActual

namespace W20ScalarT240.Terminal69OneFourthRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_three_shape := p196SeventyThreeHighShape

def Selected (w z : Nat) : Prop :=
  (w=0 ∧ z∈[15,16]) ∨
  (w=1 ∧ z∈[11,12]) ∨
  (w=2 ∧ z∈[13,15,16]) ∨
  (w=5 ∧ z=16) ∨
  (w=6 ∧ z∈[11,12,13]) ∨
  (w=7 ∧ z∈[15,16])

private theorem refine_selection (w z : Nat)
    (old : Terminal69OneFourth.Selected w z) (domain : z∈[11,12,13,15,16]) :
    Selected w z := by
  simp only [Terminal69OneFourth.Selected,List.mem_cons,List.not_mem_nil,or_false] at old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem caps_phase73_third_remaining
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+73) []).getD 2 0∈[11,12,13,15,16] := by
  have low := Terminal73ThirdLower.caps_phase73_third_at_least_eleven
    width rows hc base hb
  have no14 := Terminal73FourteenClosed.caps_phase73_third_ne_fourteen
    width rows hc base hb
  have noHigh := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
    width rows hc base hb
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have ports := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have shape := take_three_shape (rows.getD (base+73) []) (by rw [ports.1]; omega)
  have upper : (rows.getD (base+73) []).getD 2 0≤18 :=
    ports.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at noHigh ⊢
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w a b c d
  third73 : (rows.getD (base+73) []).getD 2 0∈[11,12,13,15,16]
  selected : Selected ((rows.getD (base+69) []).getD 3 0)
    ((rows.getD (base+73) []).getD 2 0)
  fourth69 : (rows.getD (base+69) []).getD 3 0∈[0,1,2,5,6,7]

theorem caps_phase69_one_fourth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 3=[12,10,1]) :
    ActualProfile rows base := by
  obtain ⟨w,a,b,c,d,p⟩ := Terminal69OneFourth.caps_phase69_one_fourth_profile
    width rows hc base hb entry
  have domain := caps_phase73_third_remaining width rows hc base hb
  have value := take_value _ _ 3 2 (by decide) p.q73
  have old : Terminal69OneFourth.Selected w.val
      ((rows.getD (base+73) []).getD 2 0) := by
    simpa only [value] using p.selected
  have selected : Selected ((rows.getD (base+69) []).getD 3 0)
      ((rows.getD (base+73) []).getD 2 0) := by
    simpa only [p.wval] using refine_selection w.val _ old domain
  have fourth : (rows.getD (base+69) []).getD 3 0∈[0,1,2,5,6,7] := by
    have h := selected
    simp only [Selected,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    omega
  exact ⟨⟨w,a,b,c,d,p⟩,domain,selected,fourth⟩

theorem caps_phase69_one_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,3]) : False := by
  have small : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  have p := caps_phase69_one_fourth_refined_profile width rows hc base hb small
  have value : (rows.getD (base+69) []).getD 3 0=3 :=
    take_value _ _ 4 3 (by decide) entry
  have h := p.fourth69
  simp only [value,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem caps_phase69_one_five_third73_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,5]) :
    (rows.getD (base+73) []).getD 2 0=16 := by
  have small : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  have p := caps_phase69_one_fourth_refined_profile width rows hc base hb small
  have value : (rows.getD (base+69) []).getD 3 0=5 :=
    take_value _ _ 4 3 (by decide) entry
  have h := p.selected
  simp only [Selected,value,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

#print axioms caps_phase73_third_remaining
#print axioms caps_phase69_one_fourth_refined_profile
#print axioms caps_phase69_one_three_excluded
#print axioms caps_phase69_one_five_third73_sixteen
end W20ScalarT240.Terminal69OneFourthRefined

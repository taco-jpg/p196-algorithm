import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightBackwardAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixZeroActual
namespace W20ScalarT240.Terminal56SixSixteenSixteenEightBackward
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196EightIncomingEdge
private abbrev actual_forward := p196EightIncomingForward
private abbrev take_value := p196EightIncomingTakeValue
private abbrev getD_bound := p196EightIncomingGetDBound
private abbrev shifted_cell := p196EightIncomingShifted

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (t m : Fin 19) (B A : Fin 2) : Prop where
  prior : ∃ a b c d e f : Fin 2,
    Terminal56SixSixteenSixteenEightSixZero.ActualProfile width rows base a b c d e f
  width_nine : 9≤width
  tval : t.val=(rows.getD (base+54) []).getD 6 0
  mval : m.val=(rows.getD (base+54) []).getD 7 0
  Bcut : B.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  Acut : A.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8
  image55 : (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) A.val).take 8
  selected : Source54 t.val m.val B.val A.val

theorem caps_phase56_six_sixteen_sixteen_eight_backward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ t m : Fin 19, ∃ B A : Fin 2, ActualProfile width rows base t m B A := by
  obtain ⟨a55,b56,c57,d58,e59,f60,p8⟩ :=
    Terminal56SixSixteenSixteenEightSixZero.caps_phase56_six_sixteen_sixteen_eight_six_zero_profile
      width rows hc base hb h56 h16 hSixteen hEight
  have incoming := p8.prior
  obtain ⟨F,G,H,future⟩ := incoming.prior
  obtain ⟨j,x,y,u,t,p,s,k,a0,b0,c0,A53,B54,C55,D56,E57,history⟩ := future.prior
  have hw8 : 8≤width := future.width_eight
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have low55 : lowCarryAt (rows.getD (base+55) [])
      (leftLow (base+55) (cut (base+55))) 8=0 := by
    change (norm ((rows.getD (base+55) []).take 8)
      (leftLow (base+55) (cut (base+55)))).2=0
    rw [incoming.q55]
    rcases hb with rfl | rfl | rfl <;> rfl
  have low56 : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 8=1 := by
    change (norm ((rows.getD (base+56) []).take 8)
      (leftLow (base+56) (cut (base+56)))).2=1
    rw [incoming.q56]
    rcases hb with rfl | rfl | rfl <;> rfl
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have wEight : width=8 := by omega
      have exit55 := ports55.2.2.2.2.2.2.1
      have exit56 := ports56.2.2.2.2.2.2.1
      rw [wEight] at exit55 exit56
      exact False.elim (no_zero_one_scalar base hb
        ⟨exit55.symm.trans low55,exit56.symm.trans low56⟩)
  have selected :
      Terminal56SixSixteenSixteenSeventh.OuterEleven y.val A53.val b0.val t.val p.val C55.val ∨
      Terminal56SixSixteenSixteenSeventh.OuterSixteen y.val A53.val b0.val t.val p.val C55.val ∨
      Terminal56SixSixteenSixteenSeventh.Middle y.val A53.val b0.val t.val p.val C55.val := by
    rcases history.selected with first | second
    · rcases first.2 with left | right
      · exact Or.inl left.2
      · exact Or.inr (Or.inl right.2)
    · exact Or.inr (Or.inr second.2.2.1)
  have pEight := history.columns.boundary.incoming.pval.trans hEight
  have tCases := Terminal56SixSixteenSixteenEightIncoming.selected_seventh54
    y.val A53.val b0.val t.val p.val C55.val
    (Nat.le_of_lt_succ A53.isLt) (Nat.le_of_lt_succ b0.isLt) selected pEight
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  let m : Fin 19 := ⟨(rows.getD (base+54) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports54.2.2.1)⟩
  have mval : m.val=(rows.getD (base+54) []).getD 7 0 := rfl
  let l := lowCarryAt (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 6
  have lb : l≤1 := ports54.2.2.2.1 6
  obtain ⟨A54,Acut,image55⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) A54.val).take 8 at image55
  have link54 : B54.val=(m.val+A54.val)/10 := by
    rw [history.columns.Bcut,mval,Acut]
    exact highCarryAt_eq _ _ 7 (by rw [ports54.1]; omega)
  have low7 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 7=(t.val+l)/10 := by
    have eq7 := lowCarryAt_succ (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6 (by rw [ports54.1]; omega)
    simpa only [←history.columns.tval] using eq7
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next54] at edge54
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have shifted := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    7 (by decide) (by omega)
  have eighth55 : (rows.getD (base+55) []).getD 7 0=5 :=
    take_value _ _ 8 7 (by decide) incoming.q55
  have image : 5=(m.val+(t.val+l)/10)%10+(t.val+B54.val)%10 := by
    have cell := eighth55.symm.trans shifted
    rw [lowDigitAt_eq _ _ 7 (by rw [ports54.1]; omega),
      highDigitAt_eq _ _ 6 (by rw [ports54.1]; omega)] at cell
    rw [←mval,←history.columns.tval,←history.columns.Bcut,low7] at cell
    exact cell
  exact ⟨t,m,B54,A54,{
    prior := ⟨a55,b56,c57,d58,e59,f60,p8⟩
    width_nine := hw9
    tval := history.columns.tval
    mval := mval
    Bcut := history.columns.Bcut
    Acut := Acut
    image55 := image55
    selected := source54_ports t.val l m.val B54.val A54.val tCases lb
      (Nat.le_of_lt_succ m.isLt) (Nat.le_of_lt_succ B54.isLt)
      (Nat.le_of_lt_succ A54.isLt) link54 image }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_backward_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    9≤width ∧ Source54
      ((rows.getD (base+54) []).getD 6 0)
      ((rows.getD (base+54) []).getD 7 0)
      (highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7)
      (highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8) := by
  obtain ⟨t,m,B,A,p⟩ := caps_phase56_six_sixteen_sixteen_eight_backward_profile
    width rows hc base hb h56 h16 hSixteen hEight
  refine ⟨p.width_nine,?_⟩
  simpa only [p.tval,p.mval,p.Bcut,p.Acut] using p.selected
#print axioms caps_phase56_six_sixteen_sixteen_eight_backward_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_backward_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightBackward

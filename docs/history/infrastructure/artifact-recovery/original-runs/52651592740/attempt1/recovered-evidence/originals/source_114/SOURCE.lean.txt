import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenFiveClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveClosedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196FiveClosedEdge
elab "p196FiveClosedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196FiveClosedForward
elab "p196FiveClosedCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196FiveClosedCut
elab "p196FiveClosedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196FiveClosedValue
elab "p196FiveClosedTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveClosedTakeSucc

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 : Terminal56SixSixteenSixteenFiveSixFuture.FiveProfile width rows base) :
    False := by
  obtain ⟨j,x,y,u,t0,p,s,k,a,b,c,A,B,C,D,E,history,_⟩ := p5.prior
  have hw8 := history.columns.boundary.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  let t := (rows.getD (base+56) []).getD 7 0
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  let l := (rows.getD (base+57) []).getD 6 0
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (by omega))
  let m := (rows.getD (base+58) []).getD 6 0
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (by omega))
  let n := (rows.getD (base+59) []).getD 6 0
  have wide56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,11,t] := by
    calc
      _=(rows.getD (base+56) []).take 7 ++ [t] :=
        take_succ_getD _ 7 (by rw [ports56.1]; omega)
      _=[14,12,6,10,16,16,11,t] := congrArg (fun q : List Nat => q ++ [t]) p5.q56
  have wide57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,9,l] := by
    calc
      _=(rows.getD (base+57) []).take 6 ++ [l] :=
        take_succ_getD _ 6 (by rw [ports57.1]; omega)
      _=[8,9,7,8,14,9,l] := congrArg (fun q : List Nat => q ++ [l]) p5.q57
  have wide58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,0,m] := by
    calc
      _=(rows.getD (base+58) []).take 6 ++ [m] :=
        take_succ_getD _ 6 (by rw [ports58.1]; omega)
      _=[16,18,14,17,9,0,m] := congrArg (fun q : List Nat => q ++ [m]) p5.q58
  have wide59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,10,n] := by
    calc
      _=(rows.getD (base+59) []).take 6 ++ [n] :=
        take_succ_getD _ 6 (by rw [ports59.1]; omega)
      _=[15,16,14,13,7,10,n] := congrArg (fun q : List Nat => q ++ [n]) p5.q59
  have tBound : t≤18 := ports56.2.2.1 t
    (List.mem_of_mem_take (by rw [wide56]; simp))
  obtain ⟨b56,b56cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+57) []).take 7=
    (step 56 ((rows.getD (base+56) []).take 8) b56.val).take 7 at out56
  have model57 : (rows.getD (base+57) []).take 7=
      (step 56 [14,12,6,10,16,16,11,t] b56.val).take 7 := by
    simpa only [wide56] using out56
  have image57 : l=(t+1)%10+(11+(t+b56.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) model57).trans (seventh57_image t b56.val)
  obtain ⟨c57,c57cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+58) []).take 7=
    (step 57 ((rows.getD (base+57) []).take 7) c57.val).take 7 at out57
  have model58 : (rows.getD (base+58) []).take 7=
      (step 57 [8,9,7,8,14,9,l] c57.val).take 7 := by
    simpa only [wide57] using out57
  have image58 : m=(l+1)%10+(l+c57.val)%10 :=
    (take_value _ _ 7 6 (by decide) model58).trans (seventh58_image l c57.val)
  obtain ⟨d58,d58cut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) d58.val).take 7 at out58
  have model59 : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,14,17,9,0,m] d58.val).take 7 := by
    simpa only [wide58] using out58
  have image59 : n=m%10+((m+d58.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) model59).trans (seventh59_image m d58.val)
  have raw57 := actual_cut width rows hc (base+57) (by omega)
    6 hw7 _ wide57 c57 c57cut
  have cut57 : (l+c57.val)/10=1 := raw57.symm.trans p5.cut57_six
  obtain ⟨e59,e59cut,_⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  have raw59 := actual_cut width rows hc (base+59) (by omega)
    6 hw7 _ wide59 e59 e59cut
  have cut59 : (n+e59.val)/10=1 := raw59.symm.trans p5.cut59_six
  exact five_column_impossible t b56.val l c57.val m d58.val n e59.val
    tBound (Nat.le_of_lt_succ b56.isLt) (Nat.le_of_lt_succ c57.isLt)
    (Nat.le_of_lt_succ d58.isLt) (Nat.le_of_lt_succ e59.isLt)
    image57 cut57 image58 image59 cut59

theorem caps_phase56_six_sixteen_sixteen_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hFive : (rows.getD (base+55) []).getD 6 0=5) : False := by
  exact profile_excluded width rows hc base hb
    (Terminal56SixSixteenSixteenFiveSixFuture.caps_phase56_six_sixteen_sixteen_five_future_profile
      width rows hc base hb h56 h16 hSixteen hFive)

#print axioms profile_excluded
#print axioms caps_phase56_six_sixteen_sixteen_five_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenFiveClosed

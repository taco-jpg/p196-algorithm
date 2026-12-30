import Lean
import P196.W20ScalarT240.Terminal57FiveThirteenRefinedAlgebra
import P196.W20ScalarT240.Terminal57FiveThirteenIncomingActual
import P196.W20ScalarT240.Terminal57FiveThirteenFutureActual

namespace W20ScalarT240.Terminal57FiveThirteenRefined
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196Thirteen57RefinedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196Thirteen57RefinedEdge

elab "p196Thirteen57RefinedExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196Thirteen57RefinedExtend

elab "p196Thirteen57RefinedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196Thirteen57RefinedValue

elab "p196Thirteen57RefinedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196Thirteen57RefinedForward


elab "p196Thirteen57RefinedCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_cut4)
private abbrev actual_cut4 := p196Thirteen57RefinedCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x v : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57FiveHighMiddle.ActualProfile rows base w x v a b c d
  incoming : ∃ u : Fin 19, ∃ A B : Fin 2,
    Terminal57FiveThirteenIncoming.ActualProfile width rows base u A B
  source_pairs : SourcePairs x.val a.val v.val
  joint : JointSelection x.val a.val v.val c.val
    ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0)

theorem caps_phase57_five_thirteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    ∃ w x v : Fin 19, ∃ a b c d : Fin 2, ActualProfile width rows base w x v a b c d := by
  obtain ⟨u,A,B,incoming⟩ := Terminal57FiveThirteenIncoming.caps_phase57_five_thirteen_incoming_profile
    width rows hc base hb hfive hthirteen
  obtain ⟨w,x,v,a,b,c,d,p⟩ := Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
    width rows hc base hb hfive (Or.inl ⟨hthirteen,incoming.source_cut⟩)
  have w13 : w.val=13 := p.wval.trans hthirteen
  have lower : 3≤x.val := by
    rw [p.xval]
    exact incoming.fifth_bounds.1
  have lowerV : 7≤v.val := p.lower13 w13
  have notV : v.val≠13 := by
    intro bad
    exact Terminal57FiveThirteenFuture.caps_phase57_five_thirteen_middle_not_thirteen
      width rows hc base hb hfive hthirteen (p.vval.symm.trans bad)
  have oldValues := (Terminal57FiveHighMiddle.selected_values _ _ _ _ p.selection).1
  have values := middle_values v.val lowerV notV oldValues
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) incoming.width_six
  have link := actual_cut4 width rows hc (base+57) (by omega) hw5 _ p.q57 a p.acut
  have cut : (x.val+a.val)/10=0 := link.symm.trans incoming.source_cut
  have q59 := p.q59raw
  rw [w13] at q59
  have vlink : v.val=(Terminal57FiveHighFifth.row59 13 x a b).getD 4 0 :=
    p.vval.trans (take_value _ _ 5 4 (by decide) q59)
  have physicalValues : (Terminal57FiveHighFifth.row59 13 x a b).getD 4 0∈[7,8,10,11,12,15] := by
    rw [←vlink]
    exact values
  have pair : SourcePairs x.val a.val v.val := by
    rw [vlink]
    exact source_certificate x a b lower cut physicalValues
  exact ⟨w,x,v,a,b,c,d,{
    prior := p
    incoming := ⟨u,A,B,incoming⟩
    source_pairs := pair
    joint := joined_selection _ _ _ _ _ _ pair p.selection }⟩

theorem caps_phase57_five_thirteen_joint_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    JointSelection ((rows.getD (base+57) []).getD 4 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)
      ((rows.getD (base+59) []).getD 4 0)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5)
      ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0) := by
  obtain ⟨w,x,v,a,b,c,d,p⟩ := caps_phase57_five_thirteen_refined_profile
    width rows hc base hb hfive hthirteen
  simpa only [p.prior.xval,p.prior.acut,p.prior.vval,p.prior.ccut] using p.joint

theorem caps_phase57_five_thirteen_fifth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    4≤(rows.getD (base+57) []).getD 4 0 ∧ (rows.getD (base+57) []).getD 4 0≤9 ∧
      ((rows.getD (base+57) []).getD 4 0=7 →
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0) ∧
      ((rows.getD (base+57) []).getD 4 0=8 →
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1) ∧
      ((rows.getD (base+57) []).getD 4 0=9 →
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0) := by
  obtain ⟨w,x,v,a,b,c,d,p⟩ := caps_phase57_five_thirteen_refined_profile
    width rows hc base hb hfive hthirteen
  have bounded := source_bounds x.val a.val v.val p.source_pairs
  simpa only [p.prior.xval,p.prior.acut] using bounded

#print axioms caps_phase57_five_thirteen_refined_profile
#print axioms caps_phase57_five_thirteen_joint_selection
#print axioms caps_phase57_five_thirteen_fifth_refined
end W20ScalarT240.Terminal57FiveThirteenRefined

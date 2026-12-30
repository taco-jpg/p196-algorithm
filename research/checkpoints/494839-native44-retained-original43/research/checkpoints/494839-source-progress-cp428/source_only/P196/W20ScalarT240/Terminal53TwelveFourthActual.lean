import Lean
import P196.W20ScalarT240.Terminal53TwelveFourthAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual

namespace W20ScalarT240.Terminal53TwelveFourth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveFourthEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196TwelveFourthEdge
elab "p196TwelveFourthExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196TwelveFourthExtend
elab "p196TwelveFourthValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196TwelveFourthValue
elab "p196TwelveFourthCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_cut3)
private abbrev actual_cut3 := p196TwelveFourthCut
elab "p196TwelveFourthForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196TwelveFourthForward

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  return53 : ∃ A B C D : Fin 2,
    Terminal53RemainingReturn.ActualProfile rows base (3 : Fin 5) A B C D
  incoming56 : ∃ z : Fin 10, ∃ u w : Fin 19, ∃ e f : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z u w e f
  xval : x.val=(rows.getD (base+53) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q53 : (rows.getD (base+53) []).take 4=[12,14,12,x.val]
  q54 : (rows.getD (base+54) []).take 4=row54 x a
  q55 : (rows.getD (base+55) []).take 4=row55 x a b
  q56 : (rows.getD (base+56) []).take 4=row56 x a b c
  q57 : (rows.getD (base+57) []).take 3=row57 x a b c d
  cut53 : (x.val+a.val)/10=1
  incoming : Terminal56FifteenProfile.IncomingSelection 7
    ((row55 x a b).getD 3 0) c.val ((row56 x a b c).getD 3 0)
  moving : Terminal56FifteenProfile.MovingSelection
    ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0)
  selected : Selection x.val a.val b.val c.val d.val
    ((row56 x a b c).getD 3 0) ((row57 x a b c d).getD 2 0)

theorem caps_phase53_twelve_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have entry3 : (rows.getD (base+53) []).take 3=
      Terminal53RemainingReturn.row53 (3 : Fin 5) := entry
  obtain ⟨A,B,C,D,earlier⟩ :=
    Terminal53RemainingReturn.caps_phase53_remaining_return_profile
      width rows hc base hb (3 : Fin 5) entry3
  have fixed : A.val=1 ∧ (rows.getD (base+56) []).take 3=[14,12,15] := by
    rcases earlier.scalar with high | low
    · exact ⟨high.2.1,earlier.q56.trans high.2.2.2⟩
    · have bad : (3 : Nat)=1 := low.1
      omega
  obtain ⟨z,u,w,e,f,inc⟩ :=
    Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
      width rows hc base hb fixed.2
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (by omega))
  let xv := (rows.getD (base+53) []).getD 3 0
  have raw53 : (rows.getD (base+53) []).take 4=[12,14,12,xv] := by
    calc
      _ = (rows.getD (base+53) []).take 3 ++ [xv] :=
        take_succ_getD _ 3 (by rw [ports53.1]; omega)
      _ = [12,14,12,xv] := congrArg (fun q : List Nat => q ++ [xv]) entry
  have xb : xv≤18 := ports53.2.2.1 xv
    (List.mem_of_mem_take (by rw [raw53]; simp))
  let x : Fin 19 := ⟨xv,Nat.lt_succ_of_le xb⟩
  have q53 : (rows.getD (base+53) []).take 4=[12,14,12,x.val] := raw53
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw4 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 x a := by
    simpa only [q53,row54] using out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 x a b := by
    simpa only [q54,row55] using out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw4 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 x a b c := by
    simpa only [q55,row56] using out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw4 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 x a b c d := by
    simpa only [q56,row57] using out56
  have link := actual_cut3 width rows hc (base+53) (by omega)
    hw4 [12,14,12,x.val] q53 a acut
  change highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
    (x.val+a.val)/10 at link
  have source_cut : (x.val+a.val)/10=1 :=
    link.symm.trans (earlier.acut.symm.trans fixed.1)
  have source_z := (Terminal56FifteenProfile.incoming_values
    z.val u.val e.val w.val inc.scalar).1
  have source_u : (row55 x a b).getD 3 0=u.val :=
    (take_value _ _ 4 3 (by decide) q55).symm.trans inc.xval.symm
  have source_c : c.val=e.val := ccut.trans inc.ccut.symm
  have source_w : (row56 x a b c).getD 3 0=w.val :=
    (take_value _ _ 4 3 (by decide) q56).symm.trans inc.moving.wval.symm
  have source_d : d.val=f.val := dcut.trans inc.moving.dcut.symm
  have target_t : (row57 x a b c d).getD 2 0=
      (rows.getD (base+57) []).getD 2 0 :=
    (take_value _ _ 3 2 (by decide) q57).symm
  have incoming : Terminal56FifteenProfile.IncomingSelection 7
      ((row55 x a b).getD 3 0) c.val ((row56 x a b c).getD 3 0) := by
    rw [source_u,source_c,source_w]
    simpa only [source_z] using inc.scalar
  have moving : Terminal56FifteenProfile.MovingSelection
      ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0) := by
    rw [source_w,source_d,target_t]
    exact inc.moving.selection
  exact ⟨x,a,b,c,d,{
    return53 := ⟨A,B,C,D,earlier⟩,
    incoming56 := ⟨z,u,w,e,f,inc⟩,
    xval := rfl,
    acut := acut,
    bcut := bcut,
    ccut := ccut,
    dcut := dcut,
    q53 := q53,
    q54 := q54,
    q55 := q55,
    q56 := q56,
    q57 := q57,
    cut53 := source_cut,
    incoming := incoming,
    moving := moving,
    selected := certificate x a b c d source_cut incoming moving }⟩

theorem caps_phase53_twelve_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    (rows.getD (base+53) []).getD 3 0∈[11,13,14,15,16,18] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase53_twelve_fourth_profile width rows hc base hb entry
  simpa only [p.xval] using fourth_values _ _ _ _ _ _ _ p.selected

#print axioms caps_phase53_twelve_fourth_profile
#print axioms caps_phase53_twelve_fourth_values
end W20ScalarT240.Terminal53TwelveFourth

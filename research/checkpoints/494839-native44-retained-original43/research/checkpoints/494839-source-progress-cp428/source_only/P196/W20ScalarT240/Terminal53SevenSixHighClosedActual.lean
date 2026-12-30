import Lean
import P196.W20ScalarT240.Terminal53SevenSixHighClosedAlgebra
import P196.W20ScalarT240.Terminal53SevenIncomingActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal53TwoFourthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal53SevenSixHighClosed
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSixHighEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196SevenSixHighEdge
elab "p196SevenSixHighValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenSixHighValue
elab "p196SevenSixHighExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenSixHighExtend
elab "p196SevenSixHighForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196SevenSixHighForward

private theorem crop_three (q : List Nat) (entry : q.take 4=[12,10,7,6]) :
    q.take 3=[12,10,7] := by
  simpa only [List.take_take] using congrArg (List.take 3) entry

private theorem source_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (values : (Q rows base 52).getD 4 0=1 ∨
      (Q rows base 52).getD 4 0=10) : 6≤width := by
  have five := caps_width_five width rows hc
  by_cases hw : width=5
  · exfalso
    have tail := caps_scalar_tail width rows hc (base+52) (by omega)
    change (Q rows base 52).getD (width-1) 0=scalar (base+52) at tail
    rw [hw] at tail
    change (Q rows base 52).getD 4 0=scalar (base+52) at tail
    have fixed : scalar (base+52)=2 ∨ scalar (base+52)=8 ∨
        scalar (base+52)=14 := by
      rcases hb with rfl | rfl | rfl <;> decide
    omega
  · omega

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2) : Prop where
  seven : Terminal53SevenIncoming.ActualProfile rows base
  prior52 : Terminal53IncomingBounds.ActualProfile rows base s t u v d
  entry53 : (Q rows base 53).take 4=[12,10,7,6]
  source_fourth52 : u.val=5 ∨ u.val=14
  source_fifth52 : v.val=1 ∨ v.val=10
  width_six : 6≤width
  linked52 : H rows base 52 5=
    ((Q rows base 52).getD 5 0+H rows base 52 6)/10
  reflected53 : (Q rows base 53).getD 4 0=
    ((Q rows base 52).getD 5 0+L rows base 52 5)%10+(v.val+d.val)%10
  fifth53_upper : (Q rows base 53).getD 4 0≤11

/-- The physical width-five boundary is discharged before reading source index five. -/
theorem caps_phase53_seven_six_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 4=[12,10,7,6]) :
    ∃ s t u v : Fin 19, ∃ d : Fin 2, IncomingProfile width rows base s t u v d := by
  have seven := Terminal53SevenIncoming.caps_phase53_seven_incoming_profile
    width rows hc base hb (crop_three _ entry)
  obtain ⟨s,t,u,v,d,inc⟩ := seven.incoming52
  have model : Terminal53IncomingBounds.row53 s.val t.val u.val v.val d.val=
      [12,10,7,6] := inc.q53.symm.trans entry
  have source := incoming_six_ports s.val t.val u.val v.val d.val inc.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) model
  have fifth52 : (Q rows base 52).getD 4 0=1 ∨
      (Q rows base 52).getD 4 0=10 := by
    simpa only [inc.vval] using source.2
  have hw := source_width_six width rows hc base hb fifth52
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc (base+52) (by omega))
  have index52 : 5<(Q rows base 52).length := by
    rw [ports52.1]
    omega
  have linked := highCarryAt_eq (Q rows base 52) (scalarCarry (base+52)) 5 index52
  change H rows base 52 5=
    ((Q rows base 52).getD 5 0+H rows base 52 6)/10 at linked
  have image := caps_moving52_reflected width rows hc base hb 4 (by omega)
  change (Q rows base 53).getD 4 0=
    ((Q rows base 52).getD 5 0+L rows base 52 5)%10+
      ((Q rows base 52).getD 4 0+
        ((Q rows base 52).getD 5 0+H rows base 52 6)/10)%10 at image
  have dcut : d.val=H rows base 52 5 := inc.dcut
  have vval : v.val=(Q rows base 52).getD 4 0 := inc.vval
  rw [←linked,←dcut,←vval] at image
  have upper : (Q rows base 53).getD 4 0≤11 := by
    rw [image]
    exact reflected_fifth_upper v.val _ _ d.val source.2 (Nat.le_of_lt_succ d.isLt)
  exact ⟨s,t,u,v,d,{
    seven := seven
    prior52 := inc
    entry53 := entry
    source_fourth52 := source.1
    source_fifth52 := source.2
    width_six := hw
    linked52 := linked
    reflected53 := image
    fifth53_upper := upper }⟩

structure HighProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b : Fin 2) : Prop where
  incoming : ∃ s t u v : Fin 19, ∃ d : Fin 2,
    IncomingProfile width rows base s t u v d
  outgoing : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal53SevenReturn.ActualProfile rows base w A B C D
  width_six : 6≤width
  acut : a.val=H rows base 53 5
  bcut : b.val=H rows base 54 5
  q53 : (Q rows base 53).take 5=[12,10,7,6,(Q rows base 53).getD 4 0]
  q54 : (Q rows base 54).take 5=[5,1,15,13,(Q rows base 54).getD 4 0]
  image53 : (Q rows base 54).take 5=
    (step 53 [12,10,7,6,(Q rows base 53).getD 4 0] a.val).take 5
  image54 : (Q rows base 55).take 5=
    (step 54 [5,1,15,13,(Q rows base 54).getD 4 0] b.val).take 5
  fifth54 : (Q rows base 54).getD 4 0=next54 ((Q rows base 53).getD 4 0) a.val
  fifth55 : (Q rows base 55).getD 4 0=next55 ((Q rows base 54).getD 4 0) b.val
  cut53_four : H rows base 53 4=1
  cut55_four : H rows base 55 4=1
  linked53 : ((Q rows base 53).getD 4 0+a.val)/10=1
  linked54 : H rows base 54 4=((Q rows base 54).getD 4 0+b.val)/10
  linked55 : ((Q rows base 55).getD 4 0+H rows base 55 5)/10=1
  cut55_five_bound : H rows base 55 5≤1
  fifth53_upper : (Q rows base 53).getD 4 0≤11

/-- Retain incoming52 and outgoing53..57 histories before using the incompatible gates. -/
theorem caps_phase53_seven_six_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 4=[12,10,7,6])
    (high : H rows base 53 4=1) :
    ∃ a b : Fin 2, HighProfile width rows base a b := by
  obtain ⟨s,t,u,v,d,inc⟩ :=
    caps_phase53_seven_six_incoming_profile width rows hc base hb entry
  have hw := inc.width_six
  obtain ⟨w,A,B,C,D,old⟩ := inc.seven.seven
  have wSix : w.val=6 :=
    old.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have AOne : A.val=1 := old.acut.trans high
  have COne : C.val=1 := by
    have selected := old.selection
    simp only [Terminal53SevenReturn.Selection,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at selected
    omega
  have cut55 : H rows base 55 4=1 := old.ccut.symm.trans COne
  have q54four : (Q rows base 54).take 4=[5,1,15,13] := by
    simpa only [Terminal53SevenReturn.row54,wSix,AOne] using old.q54
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (by omega))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have q53 : (Q rows base 53).take 5=
      [12,10,7,6,(Q rows base 53).getD 4 0] := by
    calc
      _ = (Q rows base 53).take 4 ++ [(Q rows base 53).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports53.1]; omega)
      _ = [12,10,7,6,(Q rows base 53).getD 4 0] :=
        congrArg (fun q : List Nat => q ++ [(Q rows base 53).getD 4 0]) entry
  have q54 : (Q rows base 54).take 5=
      [5,1,15,13,(Q rows base 54).getD 4 0] := by
    calc
      _ = (Q rows base 54).take 4 ++ [(Q rows base 54).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports54.1]; omega)
      _ = [5,1,15,13,(Q rows base 54).getD 4 0] :=
        congrArg (fun q : List Nat => q ++ [(Q rows base 54).getD 4 0]) q54four
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 5 (by decide) (by omega) 5 (by decide)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 5 (by decide) (by omega) 5 (by decide)
  have image53 : (Q rows base 54).take 5=
      (step 53 [12,10,7,6,(Q rows base 53).getD 4 0] a.val).take 5 := by
    simpa only [q53] using out53
  have image54 : (Q rows base 55).take 5=
      (step 54 [5,1,15,13,(Q rows base 54).getD 4 0] b.val).take 5 := by
    simpa only [q54] using out54
  have fifth54 : (Q rows base 54).getD 4 0=
      next54 ((Q rows base 53).getD 4 0) a.val :=
    (take_value _ _ 5 4 (by decide) image53).trans
      (fifth54_image _ _)
  have fifth55 : (Q rows base 55).getD 4 0=
      next55 ((Q rows base 54).getD 4 0) b.val :=
    (take_value _ _ 5 4 (by decide) image54).trans
      (fifth55_image _ _)
  have link53 := highCarryAt_eq (Q rows base 53) (scalarCarry (base+53)) 4
    (by rw [ports53.1]; omega)
  rw [←acut] at link53
  have linked53 : ((Q rows base 53).getD 4 0+a.val)/10=1 :=
    link53.symm.trans high
  have link54 := highCarryAt_eq (Q rows base 54) (scalarCarry (base+54)) 4
    (by rw [ports54.1]; omega)
  rw [←bcut] at link54
  have link55 := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55)) 4
    (by rw [ports55.1]; omega)
  have linked55 : ((Q rows base 55).getD 4 0+H rows base 55 5)/10=1 :=
    link55.symm.trans cut55
  exact ⟨a,b,{
    incoming := ⟨s,t,u,v,d,inc⟩
    outgoing := ⟨w,A,B,C,D,old⟩
    width_six := inc.width_six
    acut := acut
    bcut := bcut
    q53 := q53
    q54 := q54
    image53 := image53
    image54 := image54
    fifth54 := fifth54
    fifth55 := fifth55
    cut53_four := high
    cut55_four := cut55
    linked53 := linked53
    linked54 := link54
    linked55 := linked55
    cut55_five_bound := ports55.2.2.2.2.1 5
    fifth53_upper := inc.fifth53_upper }⟩

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (base : Nat) (a b : Fin 2)
    (p : HighProfile width rows base a b) : False := by
  have last := p.linked55
  rw [p.fifth55,p.fifth54] at last
  exact high_cut_contradiction _ a.val b.val (H rows base 55 5)
    p.fifth53_upper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    p.cut55_five_bound p.linked53 last

/-- The original conditional caller has no extra width, future-row, or carry premise. -/
theorem caps_phase53_seven_six_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 4=[12,10,7,6])
    (high : H rows base 53 4=1) : False := by
  obtain ⟨a,b,p⟩ := caps_phase53_seven_six_high_profile
    width rows hc base hb entry high
  exact profile_excluded width rows base a b p

#print axioms caps_phase53_seven_six_incoming_profile
#print axioms caps_phase53_seven_six_high_profile
#print axioms profile_excluded
#print axioms caps_phase53_seven_six_high_excluded
end W20ScalarT240.Terminal53SevenSixHighClosed

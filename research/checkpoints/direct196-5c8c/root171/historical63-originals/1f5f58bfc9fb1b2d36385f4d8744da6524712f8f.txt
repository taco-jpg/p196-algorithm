import Lean
import P196.W20ScalarT240.Terminal0SixEarlyAlgebra
import P196.W20ScalarT240.Terminal0SixFourthReturn
import P196.W20ScalarT240.Terminal5SevenSecond
import P196.W20ScalarT240.Terminal0OneLargeFourthRefinedActual

namespace W20ScalarT240.Terminal0SixEarly
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
elab "p196BaseSixEarlyTakeGetD" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal0FourthReturn
    `W20ScalarT240.Terminal0FourthReturn.take_getD)
private abbrev take_getD := p196BaseSixEarlyTakeGetD
private abbrev actual_edge := p196BaseOneRefinedEdge

private theorem take_value (q model : List Nat) (n i : Nat)
    (hi : i<n) (entry : q.take n=model) :
    q.getD i 0=model.getD i 0 := by
  have value : (q.take n).getD i 0=model.getD i 0 :=
    congrArg (fun p : List Nat => p.getD i 0) entry
  rw [take_getD q n i hi] at value
  exact value

/-- The original source and all five actual edges are retained. The phase0
cut4 and the four phase1..4 cut3s are distinct witnesses. The older cut2s
are obtained from accepted actual-row suppliers, not freely assigned. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  width_four : 4≤width
  source_choice : Choice n
  entry : (Q rows base 0).take 4=[17,3,6,n]
  ecut : e.val=highCarryAt (Q rows base 0) (scalarCarry base) 4
  acut : a.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3
  bcut : b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3
  ccut : c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3
  dcut : d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3
  inlet1 : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 2=0
  inlet2 : highCarryAt (Q rows base 2) (scalarCarry (base+2)) 2=1
  inlet3 : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 2=0
  link1 : (third1 n+a.val)/10=0
  link2 : (third2 n a.val+b.val)/10=1
  link3 : (third3 n a.val+c.val)/10=0
  image0 : (Q rows base 1).take 3=
    (step 0 ((Q rows base 0).take 4) e.val).take 3
  image1 : (Q rows base 2).take 3=
    (step 1 ((Q rows base 1).take 3) a.val).take 3
  image2 : (Q rows base 3).take 3=
    (step 2 ((Q rows base 2).take 3) b.val).take 3
  image3 : (Q rows base 4).take 3=
    (step 3 ((Q rows base 3).take 3) c.val).take 3
  image4 : (Q rows base 5).take 2=
    (step 4 ((Q rows base 4).take 3) d.val).take 2
  q1 : (Q rows base 1).take 3=[11,9,third1 n]
  q2 : (Q rows base 2).take 3=[3,9,third2 n a.val]
  q3 : (Q rows base 3).take 3=[9,13,third3 n a.val]
  q4 : (Q rows base 4).take 3=[0,7,third4 n a.val c.val]
  q5 : (Q rows base 5).take 2=[7,second5 n a.val c.val d.val]
  phase5_values : second5 n a.val c.val d.val=9 ∨
    second5 n a.val c.val d.val=10 ∨ second5 n a.val c.val d.val=14
  selected : Selected n a.val c.val (second5 n a.val c.val d.val)
  phase1_cut3_zero : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=0
  phase4_not_eleven : third4 n a.val c.val≠11
  refined : RefinedSelected n a.val c.val (second5 n a.val c.val d.val)

theorem caps_base_six_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat)
    (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2, ActualProfile width rows base n e a b c d := by
  have len0 := (caps_head_data width rows hc base (by omega)).source_length
  have size := congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil] at size
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have ports0 := edge_ports width base _ _
    (actual_edge width rows hc base (by omega))
  have nb : n≤18 := ports0.2.2.1 n
    (List.mem_of_mem_take (by rw [entry]; simp))
  have choices : Choice n :=
    Terminal0SixFourthReturn.caps_base_1736_fourth_cover_refined
      width rows hc base hb hw4 n nb entry
  obtain ⟨e,ecut,out0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 4 (by decide) hw4 3 (by decide)
  change e.val=highCarryAt (Q rows base 0) (scalarCarry base) 4 at ecut
  change (Q rows base 1).take 3=
    (step 0 ((Q rows base 0).take 4) e.val).take 3 at out0
  have source0 : (Q rows base 0).take 4=[17,3,6,n] := entry
  have q1 : (Q rows base 1).take 3=[11,9,third1 n] := by
    simpa only [source0,image0 n e.val choices (Nat.le_of_lt_succ e.isLt)] using out0
  have pair1 : (Q rows base 1).take 2=[11,9] := by
    have cropped := congrArg (List.take 2) q1
    simpa only [List.take_take] using cropped
  have inlet1 := Terminal0FourthReturn.caps_phase1_nine_inlet_zero
    width rows hc base hb (by omega) pair1
  obtain ⟨a,acut,out1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 3 (by decide) hw3 3 (by decide)
  change a.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3 at acut
  change (Q rows base 2).take 3=
    (step 1 ((Q rows base 1).take 3) a.val).take 3 at out1
  have value1 : (Q rows base 1).getD 2 0=third1 n :=
    take_value _ _ 3 2 (by decide) q1
  have len1 : (Q rows base 1).length=width :=
    (caps_head_data width rows hc (base+1) (by omega)).source_length
  have rec1 := highCarryAt_eq (Q rows base 1) (scalarCarry (base+1)) 2 (by omega)
  change highCarryAt (Q rows base 1) (scalarCarry (base+1)) 2=
    ((Q rows base 1).getD 2 0+
      highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3)/10 at rec1
  rw [inlet1,value1,←acut] at rec1
  have link1 : (third1 n+a.val)/10=0 := rec1.symm
  have q2 : (Q rows base 2).take 3=[3,9,third2 n a.val] := by
    simpa only [q1,image1 n a.val choices (Nat.le_of_lt_succ a.isLt)] using out1
  have pair2 : (Q rows base 2).take 2=[3,9] := by
    have cropped := congrArg (List.take 2) q2
    simpa only [List.take_take] using cropped
  have inlet2 := Terminal0TenZeroReturn.caps_phase2_nine_inlet_one
    width rows hc base hb (by omega) pair2
  obtain ⟨b,bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 3 (by decide) hw3 3 (by decide)
  change b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3 at bcut
  change (Q rows base 3).take 3=
    (step 2 ((Q rows base 2).take 3) b.val).take 3 at out2
  have value2 : (Q rows base 2).getD 2 0=third2 n a.val :=
    take_value _ _ 3 2 (by decide) q2
  have len2 : (Q rows base 2).length=width :=
    (caps_head_data width rows hc (base+2) (by omega)).source_length
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 2 (by omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 2=
    ((Q rows base 2).getD 2 0+
      highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3)/10 at rec2
  rw [inlet2,value2,←bcut] at rec2
  have link2 : (third2 n a.val+b.val)/10=1 := rec2.symm
  have q3 : (Q rows base 3).take 3=[9,13,third3 n a.val] := by
    simpa only [q2,image2 n a.val b.val choices
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)] using out2
  have pair3 : (Q rows base 3).take 2=[9,13] := by
    have cropped := congrArg (List.take 2) q3
    simpa only [List.take_take] using cropped
  have inlet3 := Terminal0SixFourthReturn.caps_phase3_thirteen_inlet_zero
    width rows hc base hb (by omega) pair3
  obtain ⟨c,ccut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3 at ccut
  change (Q rows base 4).take 3=
    (step 3 ((Q rows base 3).take 3) c.val).take 3 at out3
  have value3 : (Q rows base 3).getD 2 0=third3 n a.val :=
    take_value _ _ 3 2 (by decide) q3
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 2 (by omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 2=
    ((Q rows base 3).getD 2 0+
      highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3)/10 at rec3
  rw [inlet3,value3,←ccut] at rec3
  have link3 : (third3 n a.val+c.val)/10=0 := rec3.symm
  have q4 : (Q rows base 4).take 3=[0,7,third4 n a.val c.val] := by
    simpa only [q3,image3 n a.val c.val choices
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt)] using out3
  obtain ⟨d,dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3 at dcut
  change (Q rows base 5).take 2=
    (step 4 ((Q rows base 4).take 3) d.val).take 2 at out4
  have q5 : (Q rows base 5).take 2=[7,second5 n a.val c.val d.val] := by
    simpa only [q4,image4 n a.val c.val d.val choices
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt)
      (Nat.le_of_lt_succ d.isLt)] using out4
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have mbound : second5 n a.val c.val d.val≤18 := ports5.2.2.1 _
    (List.mem_of_mem_take (by rw [q5]; simp))
  have mvalues := Terminal5SevenSecond.caps_phase5_seven_second_cover
    width rows hc base hb (by omega) (second5 n a.val c.val d.val) mbound q5
  have selectedPort := selected n a.val c.val d.val choices
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt) db mvalues
  have cutZero : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=0 :=
    acut.symm.trans (selected_carry _ _ _ _ selectedPort)
  have notEleven : third4 n a.val c.val≠11 := by
    intro eq
    have literal : (Q rows base 4).take 3=[0,7,11] := by
      simpa only [eq] using q4
    exact Terminal0OneLargeFourthRefined.caps_phase4_seven_small_third_excluded
      width rows hc base hb 11 (Or.inr rfl) literal
  have refinedPort := refined_selected _ _ _ _ selectedPort notEleven
  exact ⟨e,a,b,c,d,{
    width_four:=hw4,source_choice:=choices,entry:=entry,
    ecut:=ecut,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,
    inlet1:=inlet1,inlet2:=inlet2,inlet3:=inlet3,
    link1:=link1,link2:=link2,link3:=link3,
    image0:=out0,image1:=out1,image2:=out2,image3:=out3,image4:=out4,
    q1:=q1,q2:=q2,q3:=q3,q4:=q4,q5:=q5,
    phase5_values:=mvalues,selected:=selectedPort,
    phase1_cut3_zero:=cutZero,phase4_not_eleven:=notEleven,refined:=refinedPort }⟩

theorem caps_base_six_early_cut_three_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=0 := by
  obtain ⟨e,a,b,c,d,p⟩ := caps_base_six_early_profile width rows hc base hb n entry
  exact p.phase1_cut3_zero

theorem caps_next_base_six_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2,
      ActualProfile width rows ((base+80)%240) n e a b c d := by
  exact caps_base_six_early_profile width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb) n entry

theorem caps_next_base_six_early_cut_three_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,6,n]) :
    highCarryAt (Q rows ((base+80)%240) 1)
      (scalarCarry (((base+80)%240)+1)) 3=0 := by
  obtain ⟨e,a,b,c,d,p⟩ := caps_next_base_six_early_profile width rows hc base hb n entry
  exact p.phase1_cut3_zero

#print axioms caps_base_six_early_profile
#print axioms caps_base_six_early_cut_three_zero
#print axioms caps_next_base_six_early_profile
#print axioms caps_next_base_six_early_cut_three_zero
end W20ScalarT240.Terminal0SixEarly

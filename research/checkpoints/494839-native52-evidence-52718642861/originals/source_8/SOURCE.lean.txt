import Lean
import P196.W20ScalarT240.Terminal0OneLargeFourthAlgebra
import P196.W20ScalarT240.Terminal0SixFourthReturn
import P196.W20ScalarT240.Terminal5SevenSecond

namespace W20ScalarT240.Terminal0OneLargeFourth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
elab "p196BaseOneLargeTakeGetD" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal0FourthReturn
    `W20ScalarT240.Terminal0FourthReturn.take_getD)
private abbrev take_getD := p196BaseOneLargeTakeGetD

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
  source_bounds : 12≤n ∧ n≤18
  entry : (Q rows base 0).take 4=[17,3,1,n]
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
  q1 : (Q rows base 1).take 3=[11,4,third1 n]
  q2 : (Q rows base 2).take 3=[3,9,third2 n a.val]
  q3 : (Q rows base 3).take 3=[9,13,third3 n a.val]
  q4 : (Q rows base 4).take 3=[0,7,third4 n a.val c.val]
  q5 : (Q rows base 5).take 2=[7,second5 n a.val c.val d.val]
  phase5_values : second5 n a.val c.val d.val=9 ∨
    second5 n a.val c.val d.val=10 ∨ second5 n a.val c.val d.val=14
  selected : Selected n a.val c.val (second5 n a.val c.val d.val)

theorem caps_base_one_large_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2, ActualProfile width rows base n e a b c d := by
  have len0 := (caps_head_data width rows hc base (by omega)).source_length
  have size := congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil] at size
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  obtain ⟨e,ecut,out0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 4 (by decide) hw4 3 (by decide)
  change e.val=highCarryAt (Q rows base 0) (scalarCarry base) 4 at ecut
  change (Q rows base 1).take 3=
    (step 0 ((Q rows base 0).take 4) e.val).take 3 at out0
  have source0 : (Q rows base 0).take 4=[17,3,1,n] := by
    simpa only [Q,Nat.add_zero] using entry
  have q1 : (Q rows base 1).take 3=[11,4,third1 n] := by
    simpa only [source0,image0 n e.val hn hn' (Nat.le_of_lt_succ e.isLt)] using out0
  have pair1 : (Q rows base 1).take 2=[11,4] := by
    have cropped := congrArg (List.take 2) q1
    simpa only [List.take_take] using cropped
  have inlet1 := Terminal0FourthReturn.caps_phase1_four_inlet_zero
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
    simpa only [q1,image1 (third1 n) a.val (Nat.le_of_lt_succ a.isLt) link1,
      third2] using out1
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
    simpa only [q2,image2 (third2 n a.val) b.val (Nat.le_of_lt_succ b.isLt) link2,
      third3] using out2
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
    simpa only [q3,image3 (third3 n a.val) c.val (Nat.le_of_lt_succ c.isLt) link3,
      third4] using out3
  have vbound : third3 n a.val≤9 := by dsimp only [third3]; omega
  have wbound : third4 n a.val c.val≤18 := by dsimp only [third4]; omega
  obtain ⟨d,dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3 at dcut
  change (Q rows base 5).take 2=
    (step 4 ((Q rows base 4).take 3) d.val).take 2 at out4
  have q5 : (Q rows base 5).take 2=[7,second5 n a.val c.val d.val] := by
    simpa only [q4,image4 (third4 n a.val c.val) d.val wbound
      (Nat.le_of_lt_succ d.isLt),second5] using out4
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have mquot : (third4 n a.val c.val+d.val)/10≤1 := by omega
  have mbound : second5 n a.val c.val d.val≤18 := by
    dsimp only [second5]
    omega
  have mvalues := Terminal5SevenSecond.caps_phase5_seven_second_cover
    width rows hc base hb (by omega) (second5 n a.val c.val d.val) mbound q5
  have selectedPort := selected n a.val b.val c.val d.val hn hn'
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) db link1 link2 link3 mvalues
  exact ⟨e,a,b,c,d,{
    width_four:=hw4,source_bounds:=⟨hn,hn'⟩,entry:=entry,
    ecut:=ecut,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,
    inlet1:=inlet1,inlet2:=inlet2,inlet3:=inlet3,
    link1:=link1,link2:=link2,link3:=link3,
    image0:=out0,image1:=out1,image2:=out2,image3:=out3,image4:=out4,
    q1:=q1,q2:=q2,q3:=q3,q4:=q4,q5:=q5,
    phase5_values:=mvalues,selected:=selectedPort }⟩

theorem caps_base_one_large_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    n∈[13,14,15,16] := by
  obtain ⟨e,a,b,c,d,p⟩ :=
    caps_base_one_large_fourth_profile width rows hc base hb n hn hn' entry
  exact selected_values n a.val c.val (second5 n a.val c.val d.val) p.selected

theorem caps_next_base_one_large_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2,
      ActualProfile width rows ((base+80)%240) n e a b c d := by
  exact caps_base_one_large_fourth_profile width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb) n hn hn' entry

theorem caps_next_base_one_large_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,1,n]) :
    n∈[13,14,15,16] := by
  obtain ⟨e,a,b,c,d,p⟩ :=
    caps_next_base_one_large_fourth_profile width rows hc base hb n hn hn' entry
  exact selected_values n a.val c.val (second5 n a.val c.val d.val) p.selected

#print axioms caps_base_one_large_fourth_profile
#print axioms caps_base_one_large_fourth_values
#print axioms caps_next_base_one_large_fourth_profile
#print axioms caps_next_base_one_large_fourth_values
end W20ScalarT240.Terminal0OneLargeFourth

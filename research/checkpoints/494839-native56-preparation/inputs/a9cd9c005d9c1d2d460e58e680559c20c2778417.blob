import P196.W20ScalarT240.Terminal2ElevenPortsAlgebra
import P196.W20ScalarT240.Terminal5TenThirdActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal2ElevenPorts
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev actual_edge := p196FiveFourteenEdge
private abbrev take_getD := p196FiveFourteenTakeGetD
abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

private theorem take_value (q model : List Nat) (n i : Nat)
    (hi : i<n) (entry : q.take n=model) :
    q.getD i 0=model.getD i 0 := by
  have value : (q.take n).getD i 0=model.getD i 0 :=
    congrArg (fun p : List Nat => p.getD i 0) entry
  rw [take_getD q n i hi] at value
  exact value

private theorem extend_three (q : List Nat) (a b c : Nat)
    (hp : q.take 3=[a,b,c]) (hl : 4≤q.length) :
    q.take 4=[a,b,c,q.getD 3 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws => simp_all

/-- The complete generic phase5 [7,10,t] history is retained, including
its four older cut2 witnesses and its six separate fresh witnesses. -/
abbrev FifthHistory (width : Nat) (rows : List (List Nat)) (base t : Nat) : Prop :=
  ∃ p5 p6 p7 p8 a b c d e f : Fin 2,
    Terminal5TenThird.ActualProfile width rows base t p5 p6 p7 p8 a b c d e f

structure PairProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) : Prop where
  width_five : 5≤width
  entry : (Q rows base 2).take 3=[3,9,11]
  bcut : b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3
  ccut : c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3
  dcut : d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3
  image2 : (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3
  image3 : (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3
  image4 : (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2
  q3 : (Q rows base 3).take 3=[9,13,1]
  q4 : (Q rows base 4).take 3=[0,7,3]
  q5 : (Q rows base 5).take 2=[7,10]
  phase5_values : 10+c.val=9 ∨ 10+c.val=10 ∨ 10+c.val=14
  selected : c.val=0
  phase3_cut3_zero : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3=0

theorem caps_phase2_eleven_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,11]) :
    ∃ b c d : Fin 2, PairProfile width rows base b c d := by
  have hw5 := caps_width_five width rows hc
  have hw3 : 3≤width := by omega
  obtain ⟨b,bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 3 (by decide) hw3 3 (by decide)
  change b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3 at bcut
  change (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3 at out2
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q3 : (Q rows base 3).take 3=[9,13,1] := by
    simpa only [entry,image2_three b.val bb] using out2
  obtain ⟨c,ccut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3 at ccut
  change (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3 at out3
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q4raw : (Q rows base 4).take 3=[0,7,3+c.val] := by
    simpa only [q3,image3_three c.val cb] using out3
  obtain ⟨d,dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3 at dcut
  change (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2 at out4
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q5raw : (Q rows base 5).take 2=[7,10+c.val] := by
    simpa only [q4raw,image4_three c.val d.val cb db] using out4
  have values := Terminal5SevenSecond.caps_phase5_seven_second_cover
    width rows hc base hb (by omega) (10+c.val) (by omega) q5raw
  have czero := phase3_cut_zero c.val cb values
  have q4 : (Q rows base 4).take 3=[0,7,3] := by
    simpa only [czero,Nat.add_zero] using q4raw
  have q5 : (Q rows base 5).take 2=[7,10] := by
    simpa only [czero,Nat.add_zero] using q5raw
  exact ⟨b,c,d,⟨hw5,entry,bcut,ccut,dcut,out2,out3,out4,
    q3,q4,q5,values,czero,ccut.symm.trans czero⟩⟩

/-- Both three-column and four-column actual histories remain present.
The older b/c/d cut3 witnesses are linked to the independent B/C/D
cut4 witnesses by the SAME actual rows. The complete TenThird profile
is retained, not just its four-value projection. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (b c d B C D : Fin 2) : Prop where
  prior : PairProfile width rows base b c d
  pval : p=(Q rows base 2).getD 3 0
  p_bound : p≤18
  source_four : (Q rows base 2).take 4=[3,9,11,p]
  Bcut : B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4
  Ccut : C.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4
  Dcut : D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4
  source_link : b.val=(p+B.val)/10
  middle_link : c.val=(v3 p B.val+C.val)/10
  target_link : d.val=(w4 (v3 p B.val) C.val+D.val)/10
  image2 : (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4
  image3 : (Q rows base 4).take 4=(step 3 ((Q rows base 3).take 4) C.val).take 4
  image4 : (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3
  phase3_gate : (v3 p B.val+C.val)/10=0
  q3 : (Q rows base 3).take 4=[9,13,1,v3 p B.val]
  q4 : (Q rows base 4).take 4=[0,7,3,w4 (v3 p B.val) C.val]
  q5 : (Q rows base 5).take 3=[7,10,t5 (w4 (v3 p B.val) C.val) D.val]
  fifth_history : FifthHistory width rows base (t5 (w4 (v3 p B.val) C.val) D.val)
  phase5_lower : 4≤t5 (w4 (v3 p B.val) C.val) D.val
  phase5_values : t5 (w4 (v3 p B.val) C.val) D.val=6 ∨
    t5 (w4 (v3 p B.val) C.val) D.val=8
  selected : SourcePort p B.val C.val (w4 (v3 p B.val) C.val)
    (t5 (w4 (v3 p B.val) C.val) D.val)
  fourth_values : p∈[0,4,5,9,13,14]
  late_selected :
    (t5 (w4 (v3 p B.val) C.val) D.val=6 ∧
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0 ∧
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=0) ∨
    (t5 (w4 (v3 p B.val) C.val) D.val=8 ∧
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0 ∧
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=1)
  phase5_cut3_zero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0

theorem caps_phase2_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,11]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D : Fin 2,
      ActualProfile width rows base p b c d B C D := by
  obtain ⟨b,c,d,prior⟩ := caps_phase2_eleven_pair_profile width rows hc base hb entry
  have hw5 := prior.width_five
  have hw4 : 4≤width := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  let p := (Q rows base 2).getD 3 0
  have raw2 : (Q rows base 2).take 4=[3,9,11,p] :=
    extend_three _ 3 9 11 entry (by rw [ports2.1]; exact hw4)
  have pb : p≤18 := ports2.2.2.1 p
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨B,Bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 4 (by decide) hw4 4 (by decide)
  change B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4 at Bcut
  change (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4 at out2
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have len2 : (Q rows base 2).length=width := ports2.1
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 3
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3=
    ((Q rows base 2).getD 3 0+
      highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4)/10 at rec2
  rw [←prior.bcut,←Bcut] at rec2
  have sourceLink : b.val=(p+B.val)/10 := rec2
  have q3 : (Q rows base 3).take 4=[9,13,1,v3 p B.val] := by
    simpa only [raw2,image2_four p B.val pb Bb] using out2
  obtain ⟨C,Ccut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 4 (by decide) hw4 4 (by decide)
  change C.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4 at Ccut
  change (Q rows base 4).take 4=(step 3 ((Q rows base 3).take 4) C.val).take 4 at out3
  have Cb : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 3
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3=
    ((Q rows base 3).getD 3 0+
      highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4)/10 at rec3
  rw [←prior.ccut,take_value _ _ 4 3 (by decide) q3,←Ccut] at rec3
  have middleLink : c.val=(v3 p B.val+C.val)/10 := rec3
  have gate : (v3 p B.val+C.val)/10=0 := by
    rw [←middleLink,prior.selected]
  have q4 : (Q rows base 4).take 4=[0,7,3,w4 (v3 p B.val) C.val] := by
    simpa only [q3,image3_four (v3 p B.val) C.val gate] using out3
  have wb : w4 (v3 p B.val) C.val≤18 :=
    Terminal5FourteenThird.mod_sum_bound _ _
  have vlo := v3_lower p B.val
  have wlinear := w4_linear (v3 p B.val) C.val gate
  have wlo : 2≤w4 (v3 p B.val) C.val := by omega
  obtain ⟨D,Dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) hw4 3 (by decide)
  change D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4 at Dcut
  change (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3 at out4
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 3
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3=
    ((Q rows base 4).getD 3 0+
      highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4)/10 at rec4
  rw [←prior.dcut,take_value _ _ 4 3 (by decide) q4,←Dcut] at rec4
  have targetLink : d.val=(w4 (v3 p B.val) C.val+D.val)/10 := rec4
  have q5 : (Q rows base 5).take 3=[7,10,t5 (w4 (v3 p B.val) C.val) D.val] := by
    simpa only [q4,image4_four _ D.val wb Db] using out4
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,fifth⟩ :=
    Terminal5TenThird.caps_phase5_ten_third_profile
      width rows hc base hb _ q5
  have lower := phase5_third_lower _ D.val wlo wb Db
  have values := phase5_third_values _ lower fifth.third_values
  have selected := incoming_fourth_ports p B.val C.val D.val
    pb Bb Cb Db gate values
  have late := retained_ten_selection _ a5.val c7.val values fifth.selected
  have aZero : a5.val=0 := by rcases late with h | h <;> exact h.2.1
  have cutZero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0 :=
    fifth.acut.symm.trans aZero
  refine ⟨b,c,d,p,B,C,D,?_⟩
  exact {
    prior := prior
    pval := rfl
    p_bound := pb
    source_four := raw2
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    source_link := sourceLink
    middle_link := middleLink
    target_link := targetLink
    image2 := out2
    image3 := out3
    image4 := out4
    phase3_gate := gate
    q3 := q3
    q4 := q4
    q5 := q5
    fifth_history := ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,fifth⟩
    phase5_lower := lower
    phase5_values := values
    selected := selected
    fourth_values := source_fourth_values _ _ _ _ _ selected
    late_selected := by simpa only [fifth.acut,fifth.ccut] using late
    phase5_cut3_zero := cutZero }

theorem caps_phase2_eleven_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,11]) :
    ((rows.getD (base+5) []).getD 2 0=6 ∨
      (rows.getD (base+5) []).getD 2 0=8) ∧
      highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=0 := by
  obtain ⟨b,c,d,p,B,C,D,prior⟩ := caps_phase2_eleven_profile width rows hc base hb entry
  have value : (Q rows base 5).getD 2 0=t5 (w4 (v3 p B.val) C.val) D.val :=
    take_value _ _ 3 2 (by decide) prior.q5
  exact ⟨by simpa only [value] using prior.phase5_values,prior.phase5_cut3_zero⟩

theorem caps_phase2_eleven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,11]) :
    (rows.getD (base+2) []).getD 3 0∈[0,4,5,9,13,14] := by
  obtain ⟨b,c,d,p,B,C,D,prior⟩ := caps_phase2_eleven_profile width rows hc base hb entry
  simpa only [prior.pval] using prior.fourth_values

#print axioms caps_phase2_eleven_pair_profile
#print axioms caps_phase2_eleven_profile
#print axioms caps_phase2_eleven_fifth_values
#print axioms caps_phase2_eleven_fourth_values
end W20ScalarT240.Terminal2ElevenPorts

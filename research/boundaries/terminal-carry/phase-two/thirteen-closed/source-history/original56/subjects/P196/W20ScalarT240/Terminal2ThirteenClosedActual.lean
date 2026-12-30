import P196.W20ScalarT240.Terminal2ThirteenClosedAlgebra
import P196.W20ScalarT240.Terminal5FourteenSixteenNineClosedActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal2ThirteenClosed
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

private theorem extend_four (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) (hl : 5≤q.length) :
    q.take 5=[a,b,c,d,q.getD 4 0] := by
  cases q with
  | nil => simp at hl
  | cons a0 q0 =>
    cases q0 with
    | nil => simp at hl
    | cons a1 q1 =>
      cases q1 with
      | nil => simp at hl
      | cons a2 q2 =>
        cases q2 with
        | nil => simp at hl
        | cons a3 q3 =>
          cases q3 with
          | nil => simp at hl
          | cons a4 q4 => simp_all

abbrev FifthHistory (width : Nat) (rows : List (List Nat)) (base t : Nat) : Prop :=
  ∃ p5 p6 p7 p8 a b c d e f : Fin 2,
    Terminal5FourteenThird.ActualProfile width rows base t p5 p6 p7 p8 a b c d e f

structure PairProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) : Prop where
  width_five : 5≤width
  entry : (Q rows base 2).take 3=[3,9,13]
  bcut : b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3
  ccut : c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3
  dcut : d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3
  image2 : (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3
  image3 : (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3
  image4 : (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2
  q3 : (Q rows base 3).take 3=[9,13,3]
  q4 : (Q rows base 4).take 3=[0,7,7]
  q5 : (Q rows base 5).take 2=[7,14]
  phase5_values : 14+c.val=9 ∨ 14+c.val=10 ∨ 14+c.val=14
  selected : c.val=0
  phase3_cut3_zero : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3=0

theorem caps_phase2_thirteen_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,13]) :
    ∃ b c d : Fin 2, PairProfile width rows base b c d := by
  have hw5 := caps_width_five width rows hc
  have hw3 : 3≤width := by omega
  obtain ⟨b,bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 3 (by decide) hw3 3 (by decide)
  change b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3 at bcut
  change (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3 at out2
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q3 : (Q rows base 3).take 3=[9,13,3] := by
    simpa only [entry,image2_three b.val bb] using out2
  obtain ⟨c,ccut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3 at ccut
  change (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3 at out3
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q4raw : (Q rows base 4).take 3=[0,7,7+c.val] := by
    simpa only [q3,image3_three c.val cb] using out3
  obtain ⟨d,dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3 at dcut
  change (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2 at out4
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q5raw : (Q rows base 5).take 2=[7,14+c.val] := by
    simpa only [q4raw,image4_three c.val d.val cb db] using out4
  have values := Terminal5SevenSecond.caps_phase5_seven_second_cover
    width rows hc base hb (by omega) (14+c.val) (by omega) q5raw
  have czero := phase3_cut_zero c.val cb values
  have q4 : (Q rows base 4).take 3=[0,7,7] := by
    simpa only [czero,Nat.add_zero] using q4raw
  have q5 : (Q rows base 5).take 2=[7,14] := by
    simpa only [czero,Nat.add_zero] using q5raw
  exact ⟨b,c,d,⟨hw5,entry,bcut,ccut,dcut,out2,out3,out4,
    q3,q4,q5,values,czero,ccut.symm.trans czero⟩⟩

structure ThirdProfile (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (b c d B C D : Fin 2) : Prop where
  prior : PairProfile width rows base b c d
  p_bound : p≤18
  source_four : (Q rows base 2).take 4=[3,9,13,p]
  Bcut : B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4
  Ccut : C.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4
  Dcut : D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4
  image2 : (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4
  image3 : (Q rows base 4).take 4=(step 3 ((Q rows base 3).take 4) C.val).take 4
  image4 : (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3
  phase3_gate : (v3 p B.val+C.val)/10=0
  q3 : (Q rows base 3).take 4=[9,13,3,v3 p B.val]
  q4 : (Q rows base 4).take 4=[0,7,7,w4 (v3 p B.val) C.val]
  q5_model : (Q rows base 5).take 3=[7,14,t5 (w4 (v3 p B.val) C.val) D.val]
  fifth_history : FifthHistory width rows base (t5 (w4 (v3 p B.val) C.val) D.val)
  selected : t5 (w4 (v3 p B.val) C.val) D.val=16 ∧
    ((w4 (v3 p B.val) C.val=9 ∧ D.val=0) ∨ w4 (v3 p B.val) C.val=18) ∧
    Selection p B.val C.val D.val
  q5 : (Q rows base 5).take 3=[7,14,16]
  phase5_cut3_zero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0

theorem caps_phase2_thirteen_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,13]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D : Fin 2,
      ThirdProfile width rows base p b c d B C D := by
  obtain ⟨b,c,d,prior⟩ := caps_phase2_thirteen_pair_profile width rows hc base hb entry
  have hw5 := prior.width_five
  have hw4 : 4≤width := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  let p := (Q rows base 2).getD 3 0
  have raw2 : (Q rows base 2).take 4=[3,9,13,p] :=
    extend_three _ 3 9 13 entry (by rw [ports2.1]; exact hw4)
  have pb : p≤18 := ports2.2.2.1 p
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨B,Bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 4 (by decide) hw4 4 (by decide)
  change B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4 at Bcut
  change (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4 at out2
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have q3 : (Q rows base 3).take 4=[9,13,3,v3 p B.val] := by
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
  rw [prior.phase3_cut3_zero,take_value _ _ 4 3 (by decide) q3,←Ccut] at rec3
  have gate : (v3 p B.val+C.val)/10=0 := rec3.symm
  have q4 : (Q rows base 4).take 4=[0,7,7,w4 (v3 p B.val) C.val] := by
    simpa only [q3,image3_four (v3 p B.val) C.val gate] using out3
  have wb : w4 (v3 p B.val) C.val≤18 :=
    Terminal5FourteenThird.mod_sum_bound _ _
  obtain ⟨D,Dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) hw4 3 (by decide)
  change D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4 at Dcut
  change (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3 at out4
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have q5raw : (Q rows base 5).take 3=[7,14,t5 (w4 (v3 p B.val) C.val) D.val] := by
    simpa only [q4,image4_four _ D.val wb Db] using out4
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,fifth⟩ :=
    Terminal5FourteenThird.caps_phase5_fourteen_third_profile
      width rows hc base hb _ q5raw
  have selected := incoming_fourth_ports p B.val C.val D.val
    pb Bb Cb Db gate fifth.third_values
  have q5 : (Q rows base 5).take 3=[7,14,16] := by
    simpa only [selected.1] using q5raw
  refine ⟨b,c,d,p,B,C,D,?_⟩
  exact {
    prior := prior
    p_bound := pb
    source_four := raw2
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    image2 := out2
    image3 := out3
    image4 := out4
    phase3_gate := gate
    q3 := q3
    q4 := q4
    q5_model := q5raw
    fifth_history := ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,fifth⟩
    selected := selected
    q5 := q5
    phase5_cut3_zero := fifth.phase5_cut3_zero }

/-- The incoming fifth column keeps the old actual4 cut4 D and its own
fresh actual4 cut5 K separate. The W4=18,D=0 case remains in the profile. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base p v : Nat)
    (b c d B C D K Z : Fin 2) : Prop where
  prior : ThirdProfile width rows base p b c d B C D
  v_bound : v≤18
  source_five : (Q rows base 4).take 5=[0,7,7,w4 (v3 p B.val) C.val,v]
  Kcut : K.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5
  Zcut : Z.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4
  source_link : D.val=(v+K.val)/10
  image4 : (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) K.val).take 4
  image5 : (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) Z.val).take 4
  q5 : (Q rows base 5).take 4=[7,14,16,x5 (w4 (v3 p B.val) C.val) v D.val]
  phase5_gate : (x5 (w4 (v3 p B.val) C.val) v D.val+Z.val)/10=0
  phase5_lower : 8≤x5 (w4 (v3 p B.val) C.val) v D.val
  phase5_upper : x5 (w4 (v3 p B.val) C.val) v D.val≤9
  phase5_fourth_values :
    x5 (w4 (v3 p B.val) C.val) v D.val=8 ∨
    x5 (w4 (v3 p B.val) C.val) v D.val=9

theorem caps_phase2_thirteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,13]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D : Fin 2, ∃ v : Nat, ∃ K Z : Fin 2,
      ActualProfile width rows base p v b c d B C D K Z := by
  obtain ⟨b,c,d,p,B,C,D,prior⟩ := caps_phase2_thirteen_third_profile
    width rows hc base hb entry
  have hw5 := prior.prior.width_five
  have hw4 : 4≤width := by omega
  have ports4 := edge_ports width (base+4) _ _
    (actual_edge width rows hc (base+4) (by omega))
  let v := (Q rows base 4).getD 4 0
  have raw4 : (Q rows base 4).take 5=[0,7,7,w4 (v3 p B.val) C.val,v] :=
    extend_four _ 0 7 7 _ prior.q4 (by rw [ports4.1]; exact hw5)
  have vb : v≤18 := ports4.2.2.1 v
    (List.mem_of_mem_take (by rw [raw4]; simp))
  obtain ⟨K,Kcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 5 (by decide) hw5 4 (by decide)
  change K.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5 at Kcut
  change (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) K.val).take 4 at out4
  have Kb : K.val≤1 := Nat.le_of_lt_succ K.isLt
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have wb : w4 (v3 p B.val) C.val≤18 :=
    Terminal5FourteenThird.mod_sum_bound _ _
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 4
    (by rw [ports4.1]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4=
    ((Q rows base 4).getD 4 0+
      highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5)/10 at rec4
  rw [←prior.Dcut,take_value _ _ 5 4 (by decide) raw4,←Kcut] at rec4
  have source_link : D.val=(v+K.val)/10 := rec4
  have q5 : (Q rows base 5).take 4=[7,14,16,x5 (w4 (v3 p B.val) C.val) v D.val] := by
    simpa only [raw4,image4_five _ v D.val K.val
      wb vb Db Kb source_link prior.selected.2.1] using out4
  obtain ⟨Z,Zcut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change Z.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at Zcut
  change (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) Z.val).take 4 at out5
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
    ((Q rows base 5).getD 3 0+
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
  rw [prior.phase5_cut3_zero,take_value _ _ 4 3 (by decide) q5,←Zcut] at rec5
  have gate : (x5 (w4 (v3 p B.val) C.val) v D.val+Z.val)/10=0 := rec5.symm
  have lower := phase5_fourth_lower (w4 (v3 p B.val) C.val) v D.val
    Db prior.selected.2.1
  have upper : x5 (w4 (v3 p B.val) C.val) v D.val≤9 := by omega
  have values : x5 (w4 (v3 p B.val) C.val) v D.val=8 ∨
      x5 (w4 (v3 p B.val) C.val) v D.val=9 := by omega
  refine ⟨b,c,d,p,B,C,D,v,K,Z,?_⟩
  exact {
    prior := prior
    v_bound := vb
    source_five := raw4
    Kcut := Kcut
    Zcut := Zcut
    source_link := source_link
    image4 := out4
    image5 := out5
    q5 := q5
    phase5_gate := gate
    phase5_lower := lower
    phase5_upper := upper
    phase5_fourth_values := values }

theorem caps_phase2_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,13]) : False := by
  obtain ⟨b,c,d,p,B,C,D,v,K,Z,profile⟩ :=
    caps_phase2_thirteen_profile width rows hc base hb entry
  rcases profile.phase5_fourth_values with eight | nine
  · have q5 : (Q rows base 5).take 4=[7,14,16,8] := by
      simpa only [eight] using profile.q5
    exact Terminal5FourteenSixteenNineClosed.caps_phase5_fourteen_sixteen_eight_excluded
      width rows hc base hb q5
  · have q5 : (Q rows base 5).take 4=[7,14,16,9] := by
      simpa only [nine] using profile.q5
    exact Terminal5FourteenSixteenNineClosed.caps_phase5_fourteen_sixteen_nine_excluded
      width rows hc base hb q5

#print axioms caps_phase2_thirteen_pair_profile
#print axioms caps_phase2_thirteen_third_profile
#print axioms caps_phase2_thirteen_profile
#print axioms caps_phase2_thirteen_excluded
end W20ScalarT240.Terminal2ThirteenClosed

import P196.W20ScalarT240.Terminal0SixFifteenIncomingAlgebra
import P196.W20ScalarT240.Terminal73ElevenNextSixTwoActual
import P196.W20ScalarT240.Terminal2FifteenEightActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal0SixFifteenIncoming
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

/-- The same five early witnesses and the entire phase2 return history
are retained. The source cut5 E and phase1 cut4 A are new, distinct
actual-row witnesses. In particular, old phase1 cut3 is zero. -/
structure BaseProfile (width : Nat) (rows : List (List Nat))
    (base n z v p : Nat) (e a b c d E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    : Prop where
  prior : Terminal73ElevenNextSixTwo.BaseProfile width rows base n e a b c d
  later : Terminal2FifteenPorts.ReturnProfile width rows base p
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  width_five : 5≤width
  n_values : n=1 ∨ n=10
  z_bound : z≤18
  v_bound : v≤18
  Ecut : E.val=highCarryAt (Q rows base 0) (scalarCarry base) 5
  Acut : A.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4
  q0 : (Q rows base 0).take 5=[17,3,6,n,z]
  q1 : (Q rows base 1).take 4=[11,9,7,v]
  q2 : (Q rows base 2).take 4=[3,9,15,p]
  image0 : (Q rows base 1).take 4=(step 0 ((Q rows base 0).take 5) E.val).take 4
  image1 : (Q rows base 2).take 4=(step 1 ((Q rows base 1).take 4) A.val).take 4
  v_image : v=fourth1 n z E.val
  p_image : p=v%10+(v+A.val)%10
  source_cut_link : e.val=(z+E.val)/10
  phase1_cut_link : (v+A.val)/10=0
  phase2_cut_link : b.val=(p+B.val)/10
  p_values : p∈[4,5,6,13,14,15]
  selected : Selected v A.val p b.val
  source_relation : z+1=v+9*e.val
  source_values : z∈[1,2,5,6,10,11,14,15]

theorem profile_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (e a b c d : Fin 2)
    (prior : Terminal73ElevenNextSixTwo.BaseProfile width rows base n e a b c d) :
    ∃ z v p : Nat, ∃ E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      BaseProfile width rows base n z v p
        e a b c d E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  have early : Terminal0SixEarly.ActualProfile width rows base n e a b c d :=
    prior.prior.prior
  have nvalues : n=1 ∨ n=10 := by
    have chosen := prior.selected
    rcases chosen with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have ports0 := edge_ports width base _ _
    (actual_edge width rows hc base (by omega))
  have len0 : (Q rows base 0).length=width := ports0.1
  let z := (Q rows base 0).getD 4 0
  have raw0 : (Q rows base 0).take 5=[17,3,6,n,z] := by
    calc
      _ = (Q rows base 0).take 4++[z] :=
        take_succ_getD _ 4 (by rw [len0]; omega)
      _ = [17,3,6,n,z] := by rw [early.entry]; rfl
  have zmem : z∈(Q rows base 0).take 5 := by
    rw [raw0]
    simp
  have zb : z≤18 := ports0.2.2.1 z (List.mem_of_mem_take zmem)
  obtain ⟨E,Ecut,out0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 5 (by decide) hw5 4 (by decide)
  change E.val=highCarryAt (Q rows base 0) (scalarCarry base) 5 at Ecut
  change (Q rows base 1).take 4=(step 0 ((Q rows base 0).take 5) E.val).take 4 at out0
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  let v := fourth1 n z E.val
  have q1 : (Q rows base 1).take 4=[11,9,7,v] := by
    simpa only [raw0,image0_five n z E.val nvalues zb Eb] using out0
  have ports1 := edge_ports width (base+1) _ _
    (actual_edge width rows hc (base+1) (by omega))
  have len1 : (Q rows base 1).length=width := ports1.1
  have vmem : v∈(Q rows base 1).take 4 := by
    rw [q1]
    simp
  have vb : v≤18 := ports1.2.2.1 v (List.mem_of_mem_take vmem)
  have rec0 := highCarryAt_eq (Q rows base 0) (scalarCarry base) 4
    (by rw [len0]; omega)
  change highCarryAt (Q rows base 0) (scalarCarry base) 4=
    (z+highCarryAt (Q rows base 0) (scalarCarry base) 5)/10 at rec0
  rw [←early.ecut,←Ecut] at rec0
  have link0 : e.val=(z+E.val)/10 := rec0
  obtain ⟨A,Acut,out1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 4 (by decide) hw4 4 (by decide)
  change A.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4 at Acut
  change (Q rows base 2).take 4=(step 1 ((Q rows base 1).take 4) A.val).take 4 at out1
  have Ab : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have rec1 := highCarryAt_eq (Q rows base 1) (scalarCarry (base+1)) 3
    (by rw [len1]; omega)
  change highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=
    ((Q rows base 1).getD 3 0+highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4)/10 at rec1
  rw [early.phase1_cut3_zero,take_value _ _ 4 3 (by decide) q1,←Acut] at rec1
  have link1 : (v+A.val)/10=0 := rec1.symm
  let p := v%10+(v+A.val)%10
  have q2 : (Q rows base 2).take 4=[3,9,15,p] := by
    simpa only [q1,image1_zero v A.val vb Ab link1] using out1
  have entry2 : (rows.getD (base+2) []).take 3=[3,9,15] := by
    simpa only [Q,List.take_take] using congrArg (List.take 3) q2
  obtain ⟨b2,c2,d2,p2,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,later,values⟩ :=
    Terminal2FifteenEight.caps_phase2_fifteen_six_profile width rows hc base hb entry2
  have eqb : b2=b := Fin.ext (later.incoming.prior.bcut.trans early.bcut.symm)
  have eqc : c2=c := Fin.ext (later.incoming.prior.ccut.trans early.ccut.symm)
  have eqd : d2=d := Fin.ext (later.incoming.prior.dcut.trans early.dcut.symm)
  subst b2 c2 d2
  have eqp : p2=p :=
    (take_value _ _ 4 3 (by decide) later.incoming.source_four).symm.trans
      (take_value _ _ 4 3 (by decide) q2)
  subst p2
  have len2 : (Q rows base 2).length=width :=
    (caps_head_data width rows hc (base+2) (by omega)).source_length
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 3
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3=
    ((Q rows base 2).getD 3 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4)/10 at rec2
  rw [←early.bcut,take_value _ _ 4 3 (by decide) q2,←later.incoming.Bcut] at rec2
  have link2 : b.val=(p+B.val)/10 := rec2
  have chosen := selected v A.val p b.val B.val Ab
    (Nat.le_of_lt_succ B.isLt) link1 rfl link2 values
  have vbounds := selected_bounds v A.val p b.val chosen
  have relation := source_relation n z E.val e.val v nvalues zb Eb link0 rfl
    vbounds.1 vbounds.2.1
  have zvalues := source_values z v e.val (Nat.le_of_lt_succ e.isLt)
    vbounds.2.2 relation
  exact ⟨z,v,p,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,{
    prior:=prior, later:=later, width_five:=hw5, n_values:=nvalues,
    z_bound:=zb, v_bound:=vb, Ecut:=Ecut, Acut:=Acut,
    q0:=raw0, q1:=q1, q2:=q2, image0:=out0, image1:=out1,
    v_image:=rfl, p_image:=rfl, source_cut_link:=link0,
    phase1_cut_link:=link1, phase2_cut_link:=link2,
    p_values:=values, selected:=chosen, source_relation:=relation,
    source_values:=zvalues }⟩

theorem caps_base_six_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    ∃ z v p : Nat, ∃ e a b c d E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      BaseProfile width rows base n z v p
        e a b c d E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal73ElevenNextSixTwo.caps_base_six_two_profile width rows hc base hb n entry
  obtain ⟨z,v,p,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,result⟩ :=
    profile_incoming width rows hc base hb n e a b c d prior
  exact ⟨z,v,p,e,a,b,c,d,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,result⟩

theorem caps_base_six_fifteen_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    (rows.getD base []).getD 4 0∈[1,2,5,6,10,11,14,15] ∧
    (rows.getD (base+1) []).getD 3 0∈[2,3,6,7] ∧
    (rows.getD (base+2) []).getD 3 0∈[4,5,6,13,14,15] := by
  obtain ⟨z,v,p,e,a,b,c,d,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,result⟩ :=
    caps_base_six_fifteen_incoming_profile width rows hc base hb n entry
  have zvalue : (rows.getD base []).getD 4 0=z :=
    take_value _ _ 5 4 (by decide) result.q0
  have vvalue : (rows.getD (base+1) []).getD 3 0=v :=
    take_value _ _ 4 3 (by decide) result.q1
  have pvalue : (rows.getD (base+2) []).getD 3 0=p :=
    take_value _ _ 4 3 (by decide) result.q2
  rw [zvalue,vvalue,pvalue]
  exact ⟨result.source_values,
    (selected_bounds v A.val p b.val result.selected).2.2,result.p_values⟩

/-- The original73 history and exactly the same five early witnesses
are retained. The new phase2 history is attached at its actual next base. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w s : Fin 19) (a73 b73 c73 d73 e73 f73 g73 j0 j1 j2 j3 j4 : Fin 2)
    (z v p : Nat) (E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2) : Prop where
  prior : Terminal73ElevenNextSixTwo.ActualProfile width rows base
    w s a73 b73 c73 d73 e73 f73 g73 j0 j1 j2 j3 j4
  incoming : BaseProfile width rows ((base+80)%240)
    ((rows.getD ((base+80)%240) []).getD 3 0) z v p
    j0 j1 j2 j3 j4 E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10

theorem caps_phase73_eleven_next_six_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    ∃ w s : Fin 19, ∃ a73 b73 c73 d73 e73 f73 g73 j0 j1 j2 j3 j4 : Fin 2,
    ∃ z v p : Nat, ∃ E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      OriginalProfile width rows base w s
        a73 b73 c73 d73 e73 f73 g73 j0 j1 j2 j3 j4 z v p
        E A B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  obtain ⟨w,s,a73,b73,c73,d73,e73,f73,g73,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal73ElevenNextSixTwo.caps_phase73_eleven_next_six_two_profile
      width rows hc base hb entry nextSix
  have allowed := PrefixNextBaseTransport.nextBase_allowed base hb
  obtain ⟨z,v,p,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,incoming⟩ :=
    profile_incoming width rows hc (PrefixNextBaseTransport.nextBase base) allowed
      _ j0 j1 j2 j3 j4 prior.early
  exact ⟨w,s,a73,b73,c73,d73,e73,f73,g73,j0,j1,j2,j3,j4,
    z,v,p,E,A,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,⟨prior,incoming⟩⟩

#print axioms profile_incoming
#print axioms caps_base_six_fifteen_incoming_profile
#print axioms caps_base_six_fifteen_incoming_values
#print axioms caps_phase73_eleven_next_six_fifteen_profile
end W20ScalarT240.Terminal0SixFifteenIncoming

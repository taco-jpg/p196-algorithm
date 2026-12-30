import P196.W20ScalarT240.Terminal0OneFifteenIncomingAlgebra
import P196.W20ScalarT240.Terminal2FifteenEightActual
import P196.W20ScalarT240.Terminal73ElevenNextOneTwoActual

namespace W20ScalarT240.Terminal0OneFifteenIncoming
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

abbrev FifteenHistory (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (r s t B C D : Fin 2) : Prop :=
  ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    Terminal2FifteenPorts.ReturnProfile width rows base p
      r s t B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10

/-- The full prior one-family history and the full generic phase2
future remain present. The three duplicate old cut3 witnesses are
related only by their identical actual-row definitions. E0cut5,
A1cut4 and B2/C3/D4cut4 remain separate from every older cut. -/
structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base z p : Nat)
    (e a b c d r s t E A B C D : Fin 2) : Prop where
  prior : Terminal73ElevenNextOneTwo.BaseProfile width rows base 15 e a b c d
  future : FifteenHistory width rows base p r s t B C D
  pval : p=(Q rows base 2).getD 3 0
  retained_six_values : p∈[4,5,6,13,14,15]
  width_five : 5≤width
  zval : z=(Q rows base 0).getD 4 0
  z_bound : z≤18
  source_five : (Q rows base 0).take 5=[17,3,1,15,z]
  Ecut : E.val=highCarryAt (Q rows base 0) (scalarCarry base) 5
  Acut : A.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4
  initial_link : e.val=(z+E.val)/10
  middle_link : a.val=(v1 z E.val+A.val)/10
  old_phase1_one : a.val=1
  phase1_gate : (v1 z E.val+A.val)/10=1
  image0 : (Q rows base 1).take 4=
    (step 0 ((Q rows base 0).take 5) E.val).take 4
  image1 : (Q rows base 2).take 4=
    (step 1 ((Q rows base 1).take 4) A.val).take 4
  q1 : (Q rows base 1).take 4=[11,4,7,v1 z E.val]
  q2 : (Q rows base 2).take 4=[3,9,15,p2 (v1 z E.val) A.val]
  same_p : p=p2 (v1 z E.val) A.val
  same_old_b : r.val=b.val
  same_old_c : s.val=c.val
  same_old_d : t.val=d.val
  phase1_upper : v1 z E.val≤15
  incoming_selected : IncomingPort (v1 z E.val) A.val p
  phase1_values : v1 z E.val∈[12,13]
  phase2_values : p∈[4,5,6]
  source_selected : SourcePort z (v1 z E.val)
  source_values : z∈[6,7,15,16]

theorem profile_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (e a b c d : Fin 2)
    (prior : Terminal73ElevenNextOneTwo.BaseProfile width rows base 15 e a b c d) :
    ∃ z p : Nat, ∃ r s t E A B C D : Fin 2,
      IncomingProfile width rows base z p e a b c d r s t E A B C D := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have oldOne : highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=1 :=
    prior.prior.prior.phase1_cut3_one
  have aone : a.val=1 :=
    prior.prior.prior.prior.acut.trans oldOne
  have ports0 := edge_ports width base _ _
    (actual_edge width rows hc base (by omega))
  have len0 : (Q rows base 0).length=width := ports0.1
  let z := (Q rows base 0).getD 4 0
  have source0 : (Q rows base 0).take 4=[17,3,1,15] :=
    prior.prior.prior.prior.entry
  have raw0 : (Q rows base 0).take 5=[17,3,1,15,z] :=
    extend_four _ 17 3 1 15 source0 (by rw [len0]; exact hw5)
  have zmem : z∈(Q rows base 0).take 5 := by rw [raw0]; simp
  have zb : z≤18 := ports0.2.2.1 z (List.mem_of_mem_take zmem)
  obtain ⟨E,Ecut,out0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 5 (by decide) hw5 4 (by decide)
  change E.val=highCarryAt (Q rows base 0) (scalarCarry base) 5 at Ecut
  change (Q rows base 1).take 4=
    (step 0 ((Q rows base 0).take 5) E.val).take 4 at out0
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  have rec0 := highCarryAt_eq (Q rows base 0) (scalarCarry base) 4
    (by rw [len0]; omega)
  change highCarryAt (Q rows base 0) (scalarCarry base) 4=
    ((Q rows base 0).getD 4 0+
      highCarryAt (Q rows base 0) (scalarCarry base) 5)/10 at rec0
  rw [←prior.prior.prior.prior.ecut,←Ecut] at rec0
  have initialLink : e.val=(z+E.val)/10 := rec0
  have q1 : (Q rows base 1).take 4=[11,4,7,v1 z E.val] := by
    simpa only [raw0,image0 z E.val zb Eb] using out0
  have upper := phase1_fourth_upper z E.val zb Eb
  obtain ⟨A,Acut,out1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 4 (by decide) hw4 4 (by decide)
  change A.val=highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4 at Acut
  change (Q rows base 2).take 4=
    (step 1 ((Q rows base 1).take 4) A.val).take 4 at out1
  have Ab : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have len1 : (Q rows base 1).length=width :=
    (caps_head_data width rows hc (base+1) (by omega)).source_length
  have rec1 := highCarryAt_eq (Q rows base 1) (scalarCarry (base+1)) 3
    (by rw [len1]; omega)
  change highCarryAt (Q rows base 1) (scalarCarry (base+1)) 3=
    ((Q rows base 1).getD 3 0+
      highCarryAt (Q rows base 1) (scalarCarry (base+1)) 4)/10 at rec1
  rw [←prior.prior.prior.prior.acut,take_value _ _ 4 3 (by decide) q1,←Acut] at rec1
  have middleLink : a.val=(v1 z E.val+A.val)/10 := rec1
  have gate : (v1 z E.val+A.val)/10=1 := by rw [←middleLink,aone]
  have q2 : (Q rows base 2).take 4=[3,9,15,p2 (v1 z E.val) A.val] := by
    simpa only [q1,image1 (v1 z E.val) A.val gate] using out1
  have q2three : (Q rows base 2).take 3=[3,9,15] := by
    have cropped := congrArg (List.take 3) q2
    simpa only [List.take_take] using cropped
  obtain ⟨r,s,t,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,future,sixValues⟩ :=
    Terminal2FifteenEight.caps_phase2_fifteen_six_profile
      width rows hc base hb q2three
  have pval : p=(Q rows base 2).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) future.incoming.source_four).symm
  have value2 : (Q rows base 2).getD 3 0=p2 (v1 z E.val) A.val :=
    take_value _ _ 4 3 (by decide) q2
  have sameP : p=p2 (v1 z E.val) A.val := pval.trans value2
  have selected := incoming_ports (v1 z E.val) A.val p
    upper Ab gate sameP sixValues
  have values1 := phase1_fourth_values _ _ _ selected
  have sourceSelected := source_ports z E.val zb Eb values1
  refine ⟨z,p,r,s,t,E,A,B,C,D,?_⟩
  exact {
    prior := prior
    future := ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,future⟩
    pval := pval
    retained_six_values := sixValues
    width_five := hw5
    zval := rfl
    z_bound := zb
    source_five := raw0
    Ecut := Ecut
    Acut := Acut
    initial_link := initialLink
    middle_link := middleLink
    old_phase1_one := aone
    phase1_gate := gate
    image0 := out0
    image1 := out1
    q1 := q1
    q2 := q2
    same_p := sameP
    same_old_b := future.incoming.prior.bcut.trans prior.prior.prior.prior.bcut.symm
    same_old_c := future.incoming.prior.ccut.trans prior.prior.prior.prior.ccut.symm
    same_old_d := future.incoming.prior.dcut.trans prior.prior.prior.prior.dcut.symm
    phase1_upper := upper
    incoming_selected := selected
    phase1_values := values1
    phase2_values := phase2_fourth_values _ _ _ selected
    source_selected := sourceSelected
    source_values := source_fifth_values _ _ sourceSelected }

theorem caps_base_one_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD base []).take 4=[17,3,1,15]) :
    ∃ e a b c d : Fin 2, ∃ z p : Nat, ∃ r s t E A B C D : Fin 2,
      IncomingProfile width rows base z p e a b c d r s t E A B C D := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal73ElevenNextOneTwo.caps_base_one_large_fourth_two_profile
      width rows hc base hb 15 (by decide) (by decide) entry
  obtain ⟨z,p,r,s,t,E,A,B,C,D,incoming⟩ :=
    profile_incoming width rows hc base hb e a b c d prior
  exact ⟨e,a,b,c,d,z,p,r,s,t,E,A,B,C,D,incoming⟩

theorem caps_base_one_fifteen_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD base []).take 4=[17,3,1,15]) :
    (rows.getD (base+1) []).getD 3 0∈[12,13] ∧
      (rows.getD (base+2) []).getD 3 0∈[4,5,6] ∧
      (rows.getD base []).getD 4 0∈[6,7,15,16] := by
  obtain ⟨e,a,b,c,d,z,p,r,s,t,E,A,B,C,D,old⟩ :=
    caps_base_one_fifteen_incoming_profile width rows hc base hb entry
  have value1 : (Q rows base 1).getD 3 0=v1 z E.val :=
    take_value _ _ 4 3 (by decide) old.q1
  refine ⟨?_,?_,?_⟩
  · simpa only [value1] using old.phase1_values
  · simpa only [old.pval] using old.phase2_values
  · simpa only [old.zval,Q,Nat.add_zero] using old.source_values

/-- The original73 return profile is kept whole. The new incoming
profile uses exactly its five early witnesses at the wrapped next
base; all additional cut5/cut4 witnesses remain explicit. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal73ElevenNextOneTwo.ActualProfile
    width rows base w a b c d e f g j0 j1 j2 j3 j4
  next_fifteen : (rows.getD ((base+80)%240) []).getD 3 0=15
  incoming : ∃ z p : Nat, ∃ r s t E A B C D : Fin 2,
    IncomingProfile width rows ((base+80)%240) z p
      j0 j1 j2 j3 j4 r s t E A B C D

theorem caps_phase73_eleven_next_one_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1)
    (nextFifteen : (rows.getD ((base+80)%240) []).getD 3 0=15) :
    ∃ w : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal73ElevenNextOneTwo.caps_phase73_eleven_next_one_two_profile
      width rows hc base hb entry nextOne
  have early : Terminal73ElevenNextOneTwo.BaseProfile
      width rows ((base+80)%240) 15 j0 j1 j2 j3 j4 := by
    simpa only [nextFifteen] using prior.early
  have incoming := profile_incoming width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb)
    j0 j1 j2 j3 j4 early
  exact ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,⟨prior,nextFifteen,incoming⟩⟩

theorem caps_phase73_eleven_next_one_fifteen_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1)
    (nextFifteen : (rows.getD ((base+80)%240) []).getD 3 0=15) :
    (rows.getD (((base+80)%240)+1) []).getD 3 0∈[12,13] ∧
      (rows.getD (((base+80)%240)+2) []).getD 3 0∈[4,5,6] ∧
      (rows.getD ((base+80)%240) []).getD 4 0∈[6,7,15,16] := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    caps_phase73_eleven_next_one_fifteen_incoming_profile
      width rows hc base hb entry nextOne nextFifteen
  obtain ⟨z,p,r,s,t,E,A,B,C,D,old⟩ := prior.incoming
  have value1 : (Q rows ((base+80)%240) 1).getD 3 0=v1 z E.val :=
    take_value _ _ 4 3 (by decide) old.q1
  refine ⟨?_,?_,?_⟩
  · simpa only [value1] using old.phase1_values
  · simpa only [old.pval] using old.phase2_values
  · simpa only [old.zval,Q,Nat.add_zero] using old.source_values

#print axioms profile_incoming
#print axioms caps_base_one_fifteen_incoming_profile
#print axioms caps_base_one_fifteen_incoming_values
#print axioms caps_phase73_eleven_next_one_fifteen_incoming_profile
#print axioms caps_phase73_eleven_next_one_fifteen_incoming_values
end W20ScalarT240.Terminal0OneFifteenIncoming

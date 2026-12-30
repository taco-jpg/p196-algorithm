import P196.W20ScalarT240.Terminal2FifteenPortsAlgebra
import P196.W20ScalarT240.Terminal5TenThirdActual
import P196.W20ScalarT240.Terminal0OneLargeFourthRefinedActual

namespace W20ScalarT240.Terminal2FifteenPorts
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

structure PairProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) : Prop where
  width_four : 4≤width
  entry : (Q rows base 2).take 3=[3,9,15]
  bcut : b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3
  ccut : c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3
  dcut : d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3
  image2 : (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3
  image3 : (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3
  image4 : (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2
  q3 : (Q rows base 3).take 3=[9,13,5]
  q4 : (Q rows base 4).take 3=[0,7,12]
  q5 : (Q rows base 5).take 2=[7,10]
  phase4_not_eleven : 11+c.val≠11
  selected : c.val=1
  phase3_cut3_one : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3=1

theorem caps_phase2_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    ∃ b c d : Fin 2, PairProfile width rows base b c d := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  obtain ⟨b,bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 3 (by decide) hw3 3 (by decide)
  change b.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 3 at bcut
  change (Q rows base 3).take 3=(step 2 ((Q rows base 2).take 3) b.val).take 3 at out2
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q3 : (Q rows base 3).take 3=[9,13,5] := by
    simpa only [entry,image2_three b.val bb] using out2
  obtain ⟨c,ccut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3 at ccut
  change (Q rows base 4).take 3=(step 3 ((Q rows base 3).take 3) c.val).take 3 at out3
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q4raw : (Q rows base 4).take 3=[0,7,11+c.val] := by
    simpa only [q3,image3_three c.val cb] using out3
  have notEleven : 11+c.val≠11 := by
    intro eq
    have literal : (Q rows base 4).take 3=[0,7,11] := by
      simpa only [eq] using q4raw
    exact Terminal0OneLargeFourthRefined.caps_phase4_seven_small_third_excluded
      width rows hc base hb 11 (Or.inr rfl) literal
  have cone : c.val=1 := by omega
  have q4 : (Q rows base 4).take 3=[0,7,12] := by
    simpa only [cone] using q4raw
  obtain ⟨d,dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 3 at dcut
  change (Q rows base 5).take 2=(step 4 ((Q rows base 4).take 3) d.val).take 2 at out4
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q5 : (Q rows base 5).take 2=[7,10] := by
    simpa only [q4,image4_three d.val db] using out4
  have oldOne : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 3=1 :=
    ccut.symm.trans cone
  exact ⟨b,c,d,⟨hw4,entry,bcut,ccut,dcut,out2,out3,out4,
    q3,q4,q5,notEleven,cone,oldOne⟩⟩

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (b c d B C D : Fin 2) : Prop where
  prior : PairProfile width rows base b c d
  p_bound : p≤18
  source_four : (Q rows base 2).take 4=[3,9,15,p]
  Bcut : B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4
  Ccut : C.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4
  Dcut : D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4
  image2 : (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4
  image3 : (Q rows base 4).take 4=(step 3 ((Q rows base 3).take 4) C.val).take 4
  image4 : (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3
  phase3_gate : (v3 p B.val+C.val)/10=1
  phase3_fourth_bound : v3 p B.val≤15
  q3 : (Q rows base 3).take 4=[9,13,5,v3 p B.val]
  q4 : (Q rows base 4).take 4=[0,7,12,w4 (v3 p B.val) C.val]
  q5 : (Q rows base 5).take 3=[7,10,t5 (w4 (v3 p B.val) C.val) D.val]
  phase5_third_lower : 2≤t5 (w4 (v3 p B.val) C.val) D.val

theorem caps_phase2_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D : Fin 2,
      IncomingProfile width rows base p b c d B C D := by
  obtain ⟨b,c,d,prior⟩ := caps_phase2_fifteen_profile width rows hc base hb entry
  have hw4 := prior.width_four
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let p := (Q rows base 2).getD 3 0
  have raw2 : (Q rows base 2).take 4=[3,9,15,p] :=
    extend_three _ 3 9 15 entry (by rw [len2]; exact hw4)
  have pb : p≤18 := ports2.2.2.1 p
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨B,Bcut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 4 (by decide) hw4 4 (by decide)
  change B.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4 at Bcut
  change (Q rows base 3).take 4=(step 2 ((Q rows base 2).take 4) B.val).take 4 at out2
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have q3 : (Q rows base 3).take 4=[9,13,5,v3 p B.val] := by
    simpa only [raw2,image2_four p B.val pb Bb] using out2
  have vb := phase3_fourth_upper p B.val pb Bb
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
  rw [prior.phase3_cut3_one,take_value _ _ 4 3 (by decide) q3,←Ccut] at rec3
  have gate : (v3 p B.val+C.val)/10=1 := rec3.symm
  have q4 : (Q rows base 4).take 4=[0,7,12,w4 (v3 p B.val) C.val] := by
    simpa only [q3,image3_four (v3 p B.val) C.val gate] using out3
  have wb : w4 (v3 p B.val) C.val≤18 :=
    Terminal5FourteenThird.mod_sum_bound _ _
  obtain ⟨D,Dcut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) hw4 3 (by decide)
  change D.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4 at Dcut
  change (Q rows base 5).take 3=(step 4 ((Q rows base 4).take 4) D.val).take 3 at out4
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have q5 : (Q rows base 5).take 3=[7,10,t5 (w4 (v3 p B.val) C.val) D.val] := by
    simpa only [q4,image4_four _ D.val wb Db] using out4
  exact ⟨b,c,d,p,B,C,D,⟨prior,pb,raw2,Bcut,Ccut,Dcut,out2,out3,out4,
    gate,vb,q3,q4,q5,phase5_third_lower _ _⟩⟩


/-- All six incoming and all ten future witnesses remain distinct. -/
structure ReturnProfile (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2) : Prop where
  incoming : IncomingProfile width rows base p b c d B C D
  future : Terminal5TenThird.ActualProfile width rows base
    (t5 (w4 (v3 p B.val) C.val) D.val) p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  phase5_values : t5 (w4 (v3 p B.val) C.val) D.val∈[3,6,8]
  port : IncomingPort p B.val C.val D.val
  source_values : p∈[3,4,5,6,8,12,13,14,15,17]

theorem caps_phase2_fifteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      ReturnProfile width rows base p b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  obtain ⟨b,c,d,p,B,C,D,incoming⟩ :=
    caps_phase2_fifteen_incoming_profile width rows hc base hb entry
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,future⟩ :=
    Terminal5TenThird.caps_phase5_ten_third_profile width rows hc base hb _ incoming.q5
  have values : t5 (w4 (v3 p B.val) C.val) D.val∈[3,6,8] := by
    have old := future.third_values
    have lower := incoming.phase5_third_lower
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  have port := incoming_port_gate ⟨p,Nat.lt_succ_of_le incoming.p_bound⟩ B C D
    incoming.phase3_gate values
  exact ⟨b,c,d,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    ⟨incoming,future,values,port,incoming_source_values p B.val C.val D.val port⟩⟩

theorem caps_phase2_fifteen_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    (rows.getD (base+2) []).getD 3 0∈[3,4,5,6,8,12,13,14,15,17] ∧
    (rows.getD (base+5) []).getD 2 0∈[3,6,8] := by
  obtain ⟨b,c,d,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,profile⟩ :=
    caps_phase2_fifteen_return_profile width rows hc base hb entry
  have source : (Q rows base 2).getD 3 0=p :=
    take_value _ _ 4 3 (by decide) profile.incoming.source_four
  have target : (Q rows base 5).getD 2 0=t5 (w4 (v3 p B.val) C.val) D.val :=
    take_value _ _ 3 2 (by decide) profile.incoming.q5
  exact ⟨by simpa only [source] using profile.source_values,
    by simpa only [target] using profile.phase5_values⟩

#print axioms caps_phase2_fifteen_profile
#print axioms caps_phase2_fifteen_incoming_profile
#print axioms caps_phase2_fifteen_return_profile
#print axioms caps_phase2_fifteen_values
end W20ScalarT240.Terminal2FifteenPorts

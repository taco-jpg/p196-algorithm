import P196.W20ScalarT240.Terminal17ReturnSevenIncomingActual
import P196.W20ScalarT240.Terminal13TwelveSixTenthActual
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal13SevenReturnIncomingPorts
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem reduced_seventeen (x a c : Nat) (q14 q15 q16 q17 : List Nat)
    (hp : Terminal13TwelveSixTenth.ReducedProfile x a c q14 q15 q16 q17)
    (h17 : q17=[10,7,6,8,16,16,8,10,17]) :
    x=6 ∧ a=1 ∧ c=1 ∧
    q14=[17,12,12,16,15,3,0,5,13,13] ∧
    q15=[8,11,6,10,13,9,3,5,9,8] ∧
    q16=[17,2,14,1,7,9,7,10,18,17] := by
  rcases hp with good | bad
  · rcases good with ⟨x6,a1,r14,r15,r16,r17⟩
    have value := congrArg (fun q : List Nat => q.getD 8 0) (r17.symm.trans h17)
    change 16+c=17 at value
    have c1 : c=1 := by omega
    refine ⟨x6,a1,c1,r14,r15,?_⟩
    simpa only [c1] using r16
  · rcases bad with ⟨_x7,_a0,_c0,_r14,_r15,_r16,r17⟩
    have value := congrArg (fun q : List Nat => q.getD 8 0) (r17.symm.trans h17)
    change (18 : Nat)=17 at value
    exact False.elim ((by decide : (18 : Nat)≠17) value)

structure BackwardProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal17ReturnSevenIncoming.OriginalProfile rows base k11
  value13 : (rows.getD (base+13) []).getD 9 0=6
  cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1
  cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1
  q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,6]
  q14 : (rows.getD (base+14) []).take 10=[17,12,12,16,15,3,0,5,13,13]
  q15 : (rows.getD (base+15) []).take 10=[8,11,6,10,13,9,3,5,9,8]
  q16 : (rows.getD (base+16) []).take 10=[17,2,14,1,7,9,7,10,18,17]
  source12 : ∃ j i : Fin 2, ∃ p : Fin 19, ∃ b : Fin 2,
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    (p.val=4 ∨ p.val=13) ∧
    (rows.getD (base+12) []).take 11=
      Terminal13TwelveSixTenth.source12eleven k11 j i p.val b 9
  value12 : (rows.getD (base+12) []).getD 10 0=9
  low12 : lowCarryAt (rows.getD (base+12) [])
    (leftLow (base+12) (cut (base+12))) 11=1
  cut12ten : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=0
  cut12eleven : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=0

theorem profile_backward (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (prior : Terminal17ReturnSevenIncoming.OriginalProfile rows base k11) :
    BackwardProfile rows base k11 := by
  have tenth : Terminal13TwelveSixTenth.ActualProfile rows base k11 := prior.1.1
  have incoming : Terminal13TwelveSixTenth.IncomingTenthProfile rows base k11 := tenth.1
  obtain ⟨n,a17,b18,c19,d20,e21,f22,g23,h24,refined⟩ := prior.2
  obtain ⟨x,a,b,c,d,e,xvalue,acut,_bcut,ccut,_dcut,_ecut,
    q13,_q14,_q15,_q16,_q17,reduced,_cut17eight⟩ := tenth.2
  obtain ⟨x6,a1,c1,row14fixed,row15fixed,row16fixed⟩ :=
    reduced_seventeen x.val a.val c.val _ _ _ _ reduced refined.q17
  have value13 : (rows.getD (base+13) []).getD 9 0=6 := xvalue.symm.trans x6
  have source13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,6] := by
    simpa only [x6] using q13
  obtain ⟨j,i,p,y,b0,f,g,q12,pvalue,yvalue,b0cut,_cut7,_cut8,_cut9,
    fcut,gcut,pcases,frecur,_image13,value,_lower⟩ := incoming.2
  have six_value : (y.val+1)%10+6+f.val=6 := value.symm.trans value13
  obtain ⟨y9,f0,g0⟩ := Terminal13TwelveSixTenth.incoming_six_source y f g frecur six_value
  have source12 : (rows.getD (base+12) []).take 11=
      Terminal13TwelveSixTenth.source12eleven k11 j i p.val b0 9 := by
    simpa only [y9] using q12
  have low12 : lowCarryAt (rows.getD (base+12) [])
      (leftLow (base+12) (cut (base+12))) 11=1 := by
    change (norm ((rows.getD (base+12) []).take 11)
      (leftLow (base+12) (cut (base+12)))).2=1
    rw [source12]
    let l : Fin 2 := ⟨leftLow (base+12) (cut (base+12)),
      Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    exact Terminal13TwelveSixTenth.source_low_eleven k11 j i p.val b0 l pcases
  exact {
    prior := prior
    value13 := value13
    cut13 := acut.symm.trans a1
    cut15 := ccut.symm.trans c1
    q13 := source13
    q14 := row14fixed
    q15 := row15fixed
    q16 := row16fixed
    source12 := ⟨j,i,p,b0,pvalue,b0cut,pcases,source12⟩
    value12 := yvalue.symm.trans y9
    low12 := low12
    cut12ten := fcut.symm.trans f0
    cut12eleven := gcut.symm.trans g0
  }

private theorem width_twelve_from_exits
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (low11 : lowCarryAt (rows.getD (base+12) [])
      (leftLow (base+12) (cut (base+12))) 11=1)
    (high11 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=0) :
    12≤width := by
  apply Classical.byContradiction
  intro hn
  have width11 : width=11 := by omega
  have edge12 := actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide))
  obtain ⟨_src,_dst,_coeff,_lowbound,_highbound,_lowzero,low_width,_highzero,high_width⟩ :=
    edge_ports width (base+12) _ _ edge12
  rw [width11] at low_width high_width
  have scalar_one : scalarCarry (base+12)=1 := low_width.symm.trans low11
  have scalar_zero : scalarCarry (base+12)=0 := high_width.symm.trans high11
  exact (by decide : (1 : Nat)≠0) (scalar_one.symm.trans scalar_zero)

theorem caps_original_seven_backward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    12≤width ∧ BackwardProfile rows base k11 := by
  obtain ⟨hw11,prior⟩ := Terminal17ReturnSevenIncoming.caps_original_seven_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  have backward := profile_backward rows base k11 prior
  exact ⟨width_twelve_from_exits width rows hc base hb hw11
    backward.low12 backward.cut12eleven,backward⟩

theorem caps_original_seven_width_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    12≤width :=
  (caps_original_seven_backward_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25).1

theorem caps_original_seven_backward_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    12≤width ∧ BackwardProfile rows base k11 ∧
    (rows.getD (base+13) []).getD 9 0=6 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
    (rows.getD (base+12) []).getD 10 0=9 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=0 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=0 := by
  obtain ⟨hw,backward⟩ := caps_original_seven_backward_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  exact ⟨hw,backward,backward.value13,backward.cut13,backward.cut15,
    backward.value12,backward.cut12ten,backward.cut12eleven⟩

#print axioms profile_backward
#print axioms caps_original_seven_backward_profile
#print axioms caps_original_seven_width_twelve
#print axioms caps_original_seven_backward_ports
end W20ScalarT240.Terminal13SevenReturnIncomingPorts

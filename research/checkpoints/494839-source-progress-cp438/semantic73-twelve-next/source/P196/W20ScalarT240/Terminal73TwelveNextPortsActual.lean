import Lean
import P196.W20ScalarT240.Terminal73TwelveNextPortsAlgebra
import P196.W20ScalarT240.Terminal73TwelveFourthPortsActual

namespace W20ScalarT240.Terminal73TwelveNextPorts
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196TwelvePortsEdge
private abbrev take_value := p196TwelvePortsValue
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
private abbrev actual_cut := p196TwelvePortsCut

structure LowTrace (rows : List (List Nat)) (base w v : Nat)
    (x p q : Nat) (a b c : Fin 2) : Prop where
  xval : x=(Q rows base 73).getD 4 0
  pval : p=(Q rows base 74).getD 4 0
  qval : q=(Q rows base 75).getD 4 0
  acut : a.val=H rows base 73 5
  bcut : b.val=H rows base 74 5
  ccut : c.val=H rows base 75 5
  q73 : (Q rows base 73).take 5=[11,12,12,w,x]
  q74 : (Q rows base 74).take 5=[4,6,5,v,p]
  q75 : (Q rows base 75).take 5=[10,10,11,14,q]
  image74 : (Q rows base 74).take 5=(step 73 [11,12,12,w,x] a.val).take 5
  image75 : (Q rows base 75).take 5=(step 74 [4,6,5,v,p] b.val).take 5
  source : (x+a.val)/10=0
  middle : (p+b.val)/10=0
  target : (q+c.val)/10=0

private theorem low_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w v : Nat)
    (entry73 : (Q rows base 73).take 4=[11,12,12,w])
    (entry74 : (Q rows base 74).take 4=[4,6,5,v])
    (entry75 : (Q rows base 75).take 4=[10,10,11,14])
    (zero73 : H rows base 73 4=0) (zero74 : H rows base 74 4=0)
    (zero75 : H rows base 75 4=0) :
    ∃ x p q : Nat, ∃ a b c : Fin 2, LowTrace rows base w v x p q a b c := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have ports74 := edge_ports width (base+74) _ _
    (actual_edge width rows hc (base+74) (by omega))
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  let x := (Q rows base 73).getD 4 0
  let p := (Q rows base 74).getD 4 0
  let q := (Q rows base 75).getD 4 0
  have q73 : (Q rows base 73).take 5=[11,12,12,w,x] := by
    have extension := take_succ_getD (Q rows base 73) 4 (by rw [ports73.1]; omega)
    rw [entry73] at extension
    exact extension
  have q74 : (Q rows base 74).take 5=[4,6,5,v,p] := by
    have extension := take_succ_getD (Q rows base 74) 4 (by rw [ports74.1]; omega)
    rw [entry74] at extension
    exact extension
  have q75 : (Q rows base 75).take 5=[10,10,11,14,q] := by
    have extension := take_succ_getD (Q rows base 75) 4 (by rw [ports75.1]; omega)
    rw [entry75] at extension
    exact extension
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨c,ccut,_out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image74 : (Q rows base 74).take 5=(step 73 [11,12,12,w,x] a.val).take 5 := by
    simpa only [q73] using out73
  have image75 : (Q rows base 75).take 5=(step 74 [4,6,5,v,p] b.val).take 5 := by
    simpa only [q74] using out74
  have cut73 := actual_cut width rows hc (base+73) (by omega) 4 hw5 _ q73 a acut
  have cut74 := actual_cut width rows hc (base+74) (by omega) 4 hw5 _ q74 b bcut
  have cut75 := actual_cut width rows hc (base+75) (by omega) 4 hw5 _ q75 c ccut
  change H rows base 73 4=(x+a.val)/10 at cut73
  change H rows base 74 4=(p+b.val)/10 at cut74
  change H rows base 75 4=(q+c.val)/10 at cut75
  exact ⟨x,p,q,a,b,c,{
    xval := rfl
    pval := rfl
    qval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    q73 := q73
    q74 := q74
    q75 := q75
    image74 := image74
    image75 := image75
    source := cut73.symm.trans zero73
    middle := cut74.symm.trans zero74
    target := cut75.symm.trans zero75 }⟩

theorem profile_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (a b c d e f g : Fin 2)
    (prior : Terminal73TwelveFourthPorts.ActualProfile width rows base w a b c d e f g)
    (nine : w.val=9) : False := by
  have sourcePort := prior.port.1
  have cuts : a.val=0 ∧ b.val=0 := by
    unfold Terminal73TwelveFourthPorts.SourcePort at sourcePort
    rcases sourcePort with low | high
    · exact low.2
    · omega
  have cut73 : H rows base 73 4=0 := prior.acut.symm.trans cuts.1
  have cut74 : H rows base 74 4=0 := prior.bcut.symm.trans cuts.2
  have cut75 : H rows base 75 4=0 := prior.ccut.symm.trans prior.port.2.2.2.1
  have wfix : w=(⟨9,by decide⟩ : Fin 19) := Fin.ext nine
  have afix : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext cuts.1
  have q73 : (Q rows base 73).take 4=[11,12,12,9] := by
    simpa only [nine] using prior.q73
  have q74 : (Q rows base 74).take 4=[4,6,5,9] := by
    have raw := prior.q74
    rw [wfix,afix] at raw
    exact raw.trans row74_nine
  have q75 : (Q rows base 75).take 4=[10,10,11,14] := prior.q75.trans prior.port.2.1
  obtain ⟨x,p,q,A,B,C,trace⟩ := low_trace width rows hc base hb 9 9
    q73 q74 q75 cut73 cut74 cut75
  have image74 : p=((step 73 [11,12,12,9,x] A.val).take 5).getD 4 0 :=
    trace.pval.trans (take_value _ _ 5 4 (by decide) trace.image74)
  have image75 : q=((step 74 [4,6,5,9,p] B.val).take 5).getD 4 0 :=
    trace.qval.trans (take_value _ _ 5 4 (by decide) trace.image75)
  exact nine_low_impossible x p q A.val B.val C.val
    trace.source trace.middle trace.target image74 image75

theorem profile_four_fifth_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (a b c d e f g : Fin 2)
    (prior : Terminal73TwelveFourthPorts.ActualProfile width rows base w a b c d e f g)
    (four : w.val=4) : (Q rows base 73).getD 4 0=0 := by
  have sourcePort := prior.port.1
  have cuts : a.val=0 ∧ b.val=0 := by
    unfold Terminal73TwelveFourthPorts.SourcePort at sourcePort
    rcases sourcePort with low | high
    · exact low.2
    · omega
  have cut73 : H rows base 73 4=0 := prior.acut.symm.trans cuts.1
  have cut74 : H rows base 74 4=0 := prior.bcut.symm.trans cuts.2
  have cut75 : H rows base 75 4=0 := prior.ccut.symm.trans prior.port.2.2.2.1
  have wfix : w=(⟨4,by decide⟩ : Fin 19) := Fin.ext four
  have afix : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext cuts.1
  have q73 : (Q rows base 73).take 4=[11,12,12,4] := by
    simpa only [four] using prior.q73
  have q74 : (Q rows base 74).take 4=[4,6,5,8] := by
    have raw := prior.q74
    rw [wfix,afix] at raw
    exact raw.trans row74_four
  have q75 : (Q rows base 75).take 4=[10,10,11,14] := prior.q75.trans prior.port.2.1
  obtain ⟨x,p,q,A,B,C,trace⟩ := low_trace width rows hc base hb 4 8
    q73 q74 q75 cut73 cut74 cut75
  have image74 : p=((step 73 [11,12,12,4,x] A.val).take 5).getD 4 0 :=
    trace.pval.trans (take_value _ _ 5 4 (by decide) trace.image74)
  have image75 : q=((step 74 [4,6,5,8,p] B.val).take 5).getD 4 0 :=
    trace.qval.trans (take_value _ _ 5 4 (by decide) trace.image75)
  have zero := four_low_fifth_zero x p q A.val B.val C.val
    trace.source trace.middle trace.target image74 image75
  exact trace.xval.symm.trans zero

theorem caps_phase73_twelve_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,9]) : False := by
  have triple : (Q rows base 73).take 3=[11,12,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨w,a,b,c,d,e,f,g,prior⟩ :=
    Terminal73TwelveFourthPorts.caps_phase73_twelve_profile width rows hc base hb triple
  have nine : w.val=9 :=
    prior.wval.trans (take_value _ _ 4 3 (by decide) entry)
  exact profile_nine_excluded width rows hc base hb w a b c d e f g prior nine

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
    Terminal73TwelveFourthPorts.RefinedProfile width rows base w a b c d e f g
  fourths : (Q rows base 73).getD 3 0∈[4,8]
  four_fifth : (Q rows base 73).getD 3 0=4 → (Q rows base 73).getD 4 0=0

theorem caps_phase73_twelve_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    ActualProfile width rows base := by
  obtain ⟨w,a,b,c,d,e,f,g,old⟩ :=
    Terminal73TwelveFourthPorts.caps_phase73_twelve_refined_profile width rows hc base hb entry
  have notNine : w.val≠9 := fun hn =>
    profile_nine_excluded width rows hc base hb w a b c d e f g old.prior hn
  have domain : w.val=4 ∨ w.val=8 := by
    have selected := old.source
    unfold Terminal73TwelveFourthPorts.SourcePort at selected
    omega
  have values : (Q rows base 73).getD 3 0∈[4,8] := by
    rw [←old.prior.wval]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact domain
  have fourZero : (Q rows base 73).getD 3 0=4 → (Q rows base 73).getD 4 0=0 := by
    intro hfour
    have selectedFour : w.val=4 := old.prior.wval.trans hfour
    exact profile_four_fifth_zero width rows hc base hb w a b c d e f g old.prior selectedFour
  exact ⟨⟨w,a,b,c,d,e,f,g,old⟩,values,fourZero⟩

theorem caps_phase73_twelve_four_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    (Q rows base 73).getD 3 0∈[4,8] :=
  (caps_phase73_twelve_next_profile width rows hc base hb entry).fourths

theorem caps_phase73_twelve_four_fifth_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,4]) :
    (Q rows base 73).getD 4 0=0 := by
  have triple : (Q rows base 73).take 3=[11,12,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have prior := caps_phase73_twelve_next_profile width rows hc base hb triple
  exact prior.four_fifth (take_value _ _ 4 3 (by decide) entry)

#print axioms profile_nine_excluded
#print axioms profile_four_fifth_zero
#print axioms caps_phase73_twelve_nine_excluded
#print axioms caps_phase73_twelve_next_profile
#print axioms caps_phase73_twelve_four_eight
#print axioms caps_phase73_twelve_four_fifth_zero
end W20ScalarT240.Terminal73TwelveNextPorts

import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightTightAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightTight
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196EightIncomingEdge
private abbrev actual_forward := p196EightIncomingForward
private abbrev actual_cut := p196EightIncomingCut
private abbrev take_value := p196EightIncomingTakeValue
private abbrev take_succ_getD := p196EightIncomingExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 9) (a b c d e : Fin 2) : Prop where
  prior : ∃ j A B C D E F G : Fin 2,
    Terminal56SixSixteenSixteenEightSix.ActualProfile width rows base j A B C D E F G
  xval : x.val=(rows.getD (base+61) []).getD 6 0
  q61 : (rows.getD (base+61) []).take 7=row61 x
  q62 : (rows.getD (base+62) []).take 7=row62 x a
  q63 : (rows.getD (base+63) []).take 7=row63 x a b
  q64 : (rows.getD (base+64) []).take 7=row64 x a b c
  q65 : (rows.getD (base+65) []).take 6=row65 x a b c d
  q66 : (rows.getD (base+66) []).take 6=row66 x a b c d e
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 7
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  ecut : e.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  xfour : x.val=4
  aone : a.val=1
  literal62 : (rows.getD (base+62) []).take 7=[15,12,17,8,13,0,9]
  literal63 : (rows.getD (base+63) []).take 7=[7,9,11,16,12,4,9+b.val]
  sixth65 : (rows.getD (base+65) []).getD 5 0∈[0,1,2]
  cut65_five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0

theorem caps_phase56_six_sixteen_sixteen_eight_tight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ x : Fin 9, ∃ a b c d e : Fin 2, ActualProfile width rows base x a b c d e := by
  obtain ⟨j,A0,B0,C0,D0,E0,F0,G0,prior⟩ :=
    Terminal56SixSixteenSixteenEightSix.caps_phase56_six_sixteen_sixteen_eight_six_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨t54,m54,B54,A54,backward⟩ := prior.prior
  obtain ⟨a0,b0,c0,d0,e0,f0,sixZero⟩ := backward.prior
  have hw7 : 7≤width := by have hw9 := backward.width_nine; omega
  have hw6 : 6≤width := by omega
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  let x : Fin 9 := ⟨(rows.getD (base+61) []).getD 6 0,
    Nat.lt_succ_of_le prior.seventh61_bound⟩
  have xval : x.val=(rows.getD (base+61) []).getD 6 0 := rfl
  have q61 : (rows.getD (base+61) []).take 7=row61 x := by
    rw [take_succ_getD _ 6 (by rw [ports61.1]; omega),sixZero.q61]
    rfl
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+62) []).take 7=
    (step 61 ((rows.getD (base+61) []).take 7) a.val).take 7 at out61
  rw [q61] at out61
  have q62 : (rows.getD (base+62) []).take 7=row62 x a := out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+63) []).take 7=
    (step 62 ((rows.getD (base+62) []).take 7) b.val).take 7 at out62
  rw [q62] at out62
  have q63 : (rows.getD (base+63) []).take 7=row63 x a b := out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+64) []).take 7=
    (step 63 ((rows.getD (base+63) []).take 7) c.val).take 7 at out63
  rw [q63] at out63
  have q64 : (rows.getD (base+64) []).take 7=row64 x a b c := out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+65) []).take 6=
    (step 64 ((rows.getD (base+64) []).take 7) d.val).take 6 at out64
  rw [q64] at out64
  have q65 : (rows.getD (base+65) []).take 6=row65 x a b c d := out64
  obtain ⟨e,ecut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+66) []).take 6=
    (step 65 ((rows.getD (base+65) []).take 6) e.val).take 6 at out65
  rw [q65] at out65
  have q66 : (rows.getD (base+66) []).take 6=row66 x a b c d e := out65
  have rec63 := actual_cut width rows hc (base+63) (by omega) 6 hw7 _ q63 c ccut
  have gate63 : ((row63 x a b).getD 6 0+c.val)/10=1 :=
    rec63.symm.trans prior.cut63_six
  have chosen := seventh61_four x a b c gate63
  have small65 := sixth65_small x a b c d e gate63
  have value65 := take_value _ _ 6 5 (by decide) q65
  have sixth65 : (rows.getD (base+65) []).getD 5 0∈[0,1,2] := by
    rw [value65]
    exact small65.1
  have rec65 := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65 e ecut
  exact ⟨x,a,b,c,d,e,{
    prior := ⟨j,A0,B0,C0,D0,E0,F0,G0,prior⟩
    xval := xval
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    q66 := q66
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    xfour := chosen.1
    aone := chosen.2.1
    literal62 := q62.trans chosen.2.2.1
    literal63 := q63.trans chosen.2.2.2
    sixth65 := sixth65
    cut65_five := rec65.trans small65.2 }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_tight_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+61) []).take 7=[7,6,8,14,6,0,4] ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1 ∧
    (rows.getD (base+65) []).getD 5 0∈[0,1,2] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0 := by
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    caps_phase56_six_sixteen_sixteen_eight_tight_profile
      width rows hc base hb h56 h16 hSixteen hEight
  refine ⟨?_,p.acut.symm.trans p.aone,p.sixth65,p.cut65_five⟩
  simpa only [row61,p.xfour] using p.q61

#print axioms caps_phase56_six_sixteen_sixteen_eight_tight_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_tight_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightTight

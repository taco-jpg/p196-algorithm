import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveExact57Actual
import P196.W20ScalarT240.Terminal61EightSixteenSixteenLowActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncoming
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

elab "p196TwelveSixteenExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightSixteenSixteenLowActual
    `W20ScalarT240.Terminal61EightSixteenSixteenLow.actual_extend)
private abbrev actual_extend := p196TwelveSixteenExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y r u v : Fin 19) (A B C D : Fin 2) : Prop where
  prior : ∃ c d e f : Fin 2,
    Terminal56SixSixteenTwelveExact57.ActualProfile width rows base c d e f
  later : ∃ b d : Fin 2,
    Terminal61EightSixteenSixteenLow.ActualProfile width rows base b d
  yval : y.val=(rows.getD (base+57) []).getD 6 0
  rval : r.val=(rows.getD (base+58) []).getD 6 0
  uval : u.val=(rows.getD (base+59) []).getD 6 0
  vval : v.val=(rows.getD (base+60) []).getD 6 0
  Acut : A.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  Bcut : B.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,y.val]
  q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,1,2,r.val]
  q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,9,3,u.val]
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,9,7,v.val]
  seventh59 : u.val=5
  seventh60 : v.val=10
  cut59_seven : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=0
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1
  branches :
    (y.val=11 ∧ A.val=0 ∧ r.val=3 ∧
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0) ∨
    (y.val=15 ∧ A.val=1 ∧ r.val=12 ∧
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1)

theorem caps_phase56_six_sixteen_twelve_sixteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    ∃ (y r u v : Fin 19) (A B C D : Fin 2),
      ActualProfile width rows base y r u v A B C D := by
  obtain ⟨c,d,e,f,p⟩ :=
    Terminal56SixSixteenTwelveExact57.caps_phase56_six_sixteen_twelve_exact57_profile
      width rows hc base hb h56 h16 h12
  have ce : c.val=1 ∧ e.val=0 := by
    have ports := p.ports
    rcases ports with h | h | h <;> omega
  obtain ⟨z,a,b,k,high⟩ := p.high
  have history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K := by
    obtain ⟨w,x,l,m,n,o,h⟩ := high.high61
    exact ⟨w,x,k,l,m,n,o,h⟩
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,16,16] := by
    simpa only [ce.1,ce.2] using p.q61
  obtain ⟨b64,d64,later⟩ :=
    Terminal61EightSixteenSixteenLow.caps_phase61_eight_sixteen_sixteen_low_profile
      width rows hc base hb entry61 history
  have eight61 : (rows.getD (base+61) []).getD 5 0=8 :=
    take_value _ _ 6 5 (by decide) later.q61
  have q58six : (rows.getD (base+58) []).take 6=[16,18,14,17,1,2] := by
    simpa only [ce.1] using p.q58
  have q59six : (rows.getD (base+59) []).take 6=[15,16,14,13,9,3] := by
    simpa only [ce.1] using p.q59
  have q60six : (rows.getD (base+60) []).take 6=[11,14,10,7,9,7] := by
    simpa only [ce.1,ce.2] using p.q60
  obtain ⟨y,yval,q57⟩ := actual_extend width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 6 high.width_seven _ p.prior.q57
  obtain ⟨r,rval,q58⟩ := actual_extend width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 high.width_seven _ q58six
  obtain ⟨u,uval,q59⟩ := actual_extend width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 high.width_seven _ q59six
  obtain ⟨v,vval,q60⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 high.width_seven _ q60six
  change (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,y.val] at q57
  change (rows.getD (base+58) []).take 7=[16,18,14,17,1,2,r.val] at q58
  change (rows.getD (base+59) []).take 7=[15,16,14,13,9,3,u.val] at q59
  change (rows.getD (base+60) []).take 7=[11,14,10,7,9,7,v.val] at q60
  obtain ⟨A,Acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨B,Bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨C,Ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨D,Dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) high.width_seven 6 (by decide)
  change (rows.getD (base+58) []).take 7=
    (Terminal76Boundary.step 57 ((rows.getD (base+57) []).take 7) A.val).take 7 at out57
  change (rows.getD (base+59) []).take 7=
    (Terminal76Boundary.step 58 ((rows.getD (base+58) []).take 7) B.val).take 7 at out58
  change (rows.getD (base+60) []).take 7=
    (Terminal76Boundary.step 59 ((rows.getD (base+59) []).take 7) C.val).take 7 at out59
  change (rows.getD (base+61) []).take 6=
    (Terminal76Boundary.step 60 ((rows.getD (base+60) []).take 7) D.val).take 6 at out60
  rw [q57] at out57
  rw [q58] at out58
  rw [q59] at out59
  rw [q60] at out60
  have image58 : r.val=(y.val+1)%10+(y.val+A.val)%10 :=
    rval.trans ((take_value _ _ 7 6 (by decide) out57).trans (coordinate57 y.val A.val))
  have image59 : u.val=r.val%10+(2+(r.val+B.val)/10)%10 :=
    uval.trans ((take_value _ _ 7 6 (by decide) out58).trans (coordinate58 r.val B.val))
  have image60 : v.val=u.val%10+(u.val+C.val)%10 :=
    vval.trans ((take_value _ _ 7 6 (by decide) out59).trans (coordinate59 u.val C.val))
  have image61 : 8=v.val%10+(7+(v.val+D.val)/10)%10 :=
    eight61.symm.trans ((take_value _ _ 6 5 (by decide) out60).trans (coordinate60 v.val D.val))
  have rec57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    6 high.width_seven _ q57 A Acut
  have rec58 := actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
    6 high.width_seven _ q58 B Bcut
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    6 high.width_seven _ q59 C Ccut
  have rec60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    6 high.width_seven _ q60 D Dcut
  have gate57 : (y.val+A.val)/10=1 := rec57.symm.trans (p.ccut.symm.trans ce.1)
  have gate59 : (u.val+C.val)/10=0 := rec59.symm.trans (p.ecut.symm.trans ce.2)
  have selected := incoming_joint y r u v A B C D gate57 gate59 image58 image59 image60 image61
  have branches :
      (y.val=11 ∧ A.val=0 ∧ r.val=3 ∧
        highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0) ∨
      (y.val=15 ∧ A.val=1 ∧ r.val=12 ∧
        highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1) := by
    rcases selected.2.2.2.2 with low | high
    · exact Or.inl ⟨low.1,low.2.1,low.2.2.1,rec58.trans low.2.2.2⟩
    · exact Or.inr ⟨high.1,high.2.1,high.2.2.1,rec58.trans high.2.2.2⟩
  exact ⟨y,r,u,v,A,B,C,D,{
    prior := ⟨c,d,e,f,p⟩
    later := ⟨b64,d64,later⟩
    yval := yval
    rval := rval
    uval := uval
    vval := vval
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    seventh59 := selected.1
    seventh60 := selected.2.2.1
    cut59_seven := Ccut.symm.trans selected.2.1
    cut60_six := rec60.trans selected.2.2.2.1
    branches := branches }⟩

theorem caps_phase56_six_sixteen_twelve_sixteen_incoming_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    (rows.getD (base+59) []).take 7=[15,16,14,13,9,3,5] ∧
    (rows.getD (base+60) []).take 7=[11,14,10,7,9,7,10] ∧
    ((rows.getD (base+57) []).getD 6 0=11 ∨
     (rows.getD (base+57) []).getD 6 0=15) := by
  obtain ⟨y,r,u,v,A,B,C,D,p⟩ :=
    caps_phase56_six_sixteen_twelve_sixteen_incoming_profile
      width rows hc base hb h56 h16 h12 h61
  refine ⟨?_,?_,?_⟩
  · simpa only [p.seventh59] using p.q59
  · simpa only [p.seventh60] using p.q60
  · rcases p.branches with low | high
    · exact Or.inl (p.yval.symm.trans low.1)
    · exact Or.inr (p.yval.symm.trans high.1)

#print axioms caps_phase56_six_sixteen_twelve_sixteen_incoming_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_incoming_rows
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncoming

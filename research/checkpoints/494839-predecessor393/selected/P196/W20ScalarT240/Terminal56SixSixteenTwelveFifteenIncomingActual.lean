import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveExact57Actual
import P196.W20ScalarT240.Terminal61EightSixteenFifteenSixthActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

elab "p196TwelveFifteenExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightSixteenFifteenSixthActual
    `W20ScalarT240.Terminal61EightSixteenFifteenSixth.actual_extend)
private abbrev actual_extend := p196TwelveFifteenExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s R : Fin 19) (K A B C D : Fin 2) : Prop where
  prior : ∃ c d e f : Fin 2,
    Terminal56SixSixteenTwelveExact57.ActualProfile width rows base c d e f
  later : ∃ y t z v u : Fin 19, ∃ a b c d : Fin 2,
    Terminal61EightSixteenFifteenSixth.ActualProfile width rows base y t z v u a b c d
  width_eight : 8≤width
  seventh56 : s.val=(rows.getD (base+56) []).getD 6 0
  eighth56 : R.val=(rows.getD (base+56) []).getD 7 0
  source56 : s.val=7 ∨ s.val=16
  Kcut : K.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  Acut : A.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  Bcut : B.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,s.val,R.val]
  q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,9]
  q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,1,1,9]
  q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,9,2,11]
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,9,6,2]
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,16,15,8]
  cut57six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0
  cut58six : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1
  cut59six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1
  cut60six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0
  cut57seven : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0
  cut58seven : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7=1
  cut59seven : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=0
  cut62five : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1
  selected : (R.val=2 ∧ highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0) ∨
    (R.val=11 ∧ highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)

theorem caps_phase56_six_sixteen_twelve_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=15) :
    ∃ s R : Fin 19, ∃ K A B C D : Fin 2,
      ActualProfile width rows base s R K A B C D := by
  obtain ⟨c57,d58,e59,f60,p⟩ :=
    Terminal56SixSixteenTwelveExact57.caps_phase56_six_sixteen_twelve_exact57_profile
      width rows hc base hb h56 h16 h12
  have ce : c57.val=0 ∧ e59.val=1 := by
    have ports := p.ports
    rcases ports with first | second | third <;> omega
  obtain ⟨Z55,A55,B56,k61,high⟩ := p.high
  obtain ⟨j,x,a53,b54,c55,A53,C54,y53,t54,zSource,source⟩ := p.prior.prior
  have hw8 : 8≤width := source.prior.original.width_eight
  have history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K := by
    obtain ⟨w,x,l,m,n,o,h⟩ := high.high61
    exact ⟨w,x,k61,l,m,n,o,h⟩
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,16,15] := by
    simpa only [ce.1,ce.2] using p.q61
  have q58six : (rows.getD (base+58) []).take 6=[16,18,14,17,1,1] := by
    simpa only [ce.1] using p.q58
  have q59six : (rows.getD (base+59) []).take 6=[15,16,14,13,9,2] := by
    simpa only [ce.1] using p.q59
  have q60six : (rows.getD (base+60) []).take 6=[11,14,10,7,9,6] := by
    simpa only [ce.1,ce.2] using p.q60
  have entry60 : (rows.getD (base+60) []).take 4=[11,14,10,7] := by
    have cropped := congrArg (List.take 4) q60six
    simpa only [List.take_take] using cropped
  obtain ⟨y61,t62,z63,v64,u65,a61,b62,c63,d64,later,eight61,cut62⟩ :=
    Terminal61EightSixteenFifteenSixth.caps_phase60_seven_phase61_fifteen_sixth_eight_profile
      width rows hc base hb entry60 entry61 history
  have yEight : y61.val=8 := later.yval.trans eight61
  have q61six : (rows.getD (base+61) []).take 6=[7,6,8,16,15,8] := by
    simpa only [yEight] using later.q61
  obtain ⟨y,yval,q57⟩ := actual_extend width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 6 high.width_seven _ p.prior.q57
  obtain ⟨r,rval,q58⟩ := actual_extend width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 high.width_seven _ q58six
  obtain ⟨u,uval,q59⟩ := actual_extend width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 high.width_seven _ q59six
  obtain ⟨v,vval,q60⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 high.width_seven _ q60six
  change (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,y.val] at q57
  change (rows.getD (base+58) []).take 7=[16,18,14,17,1,1,r.val] at q58
  change (rows.getD (base+59) []).take 7=[15,16,14,13,9,2,u.val] at q59
  change (rows.getD (base+60) []).take 7=[11,14,10,7,9,6,v.val] at q60
  obtain ⟨A,Acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨B,Bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨C,Ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) high.width_seven 7 (by decide)
  obtain ⟨D,Dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) high.width_seven 6 (by decide)
  change (rows.getD (base+58) []).take 7=
    (step 57 ((rows.getD (base+57) []).take 7) A.val).take 7 at out57
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) B.val).take 7 at out58
  change (rows.getD (base+60) []).take 7=
    (step 59 ((rows.getD (base+59) []).take 7) C.val).take 7 at out59
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) D.val).take 6 at out60
  rw [q57] at out57
  rw [q58] at out58
  rw [q59] at out59
  rw [q60] at out60
  have image58 : r.val=(y.val+1)%10+(y.val+A.val)%10 :=
    rval.trans ((take_value _ _ 7 6 (by decide) out57).trans
      (Terminal56SixSixteenTwelveSixteenIncoming.coordinate57 y.val A.val))
  have image59 : u.val=r.val%10+(1+(r.val+B.val)/10)%10 :=
    uval.trans ((take_value _ _ 7 6 (by decide) out58).trans
      (Terminal56SixSixteenTwelveFourteenClosed.coordinate58 r.val B.val))
  have image60 : v.val=u.val%10+(u.val+C.val)%10 :=
    vval.trans ((take_value _ _ 7 6 (by decide) out59).trans
      (Terminal56SixSixteenTwelveFourteenClosed.coordinate59 u.val C.val))
  have image61 : 8=v.val%10+(6+(v.val+D.val)/10)%10 :=
    eight61.symm.trans ((take_value _ _ 6 5 (by decide) out60).trans
      (coordinate60 v.val D.val))
  have rec57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    6 high.width_seven _ q57 A Acut
  have rec58 := actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
    6 high.width_seven _ q58 B Bcut
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    6 high.width_seven _ q59 C Ccut
  have rec60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    6 high.width_seven _ q60 D Dcut
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=
    (y.val+A.val)/10 at rec57
  change highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=
    (r.val+B.val)/10 at rec58
  change highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=
    (u.val+C.val)/10 at rec59
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=
    (v.val+D.val)/10 at rec60
  have gate57 : (y.val+A.val)/10=0 := rec57.symm.trans (p.ccut.symm.trans ce.1)
  have gate59 : (u.val+C.val)/10=1 := rec59.symm.trans (p.ecut.symm.trans ce.2)
  obtain ⟨uEleven,Czero,vTwo,vZero,rNine,Bone,Azero,yCases⟩ :=
    incoming_joint y r u v A B C D gate57 gate59 image58 image59 image60 image61
  have before56 : ∃ s : Fin 19, (s.val=7 ∨ s.val=16) ∧
      (rows.getD (base+56) []).take 7=[14,12,6,10,16,12,s.val] := by
    have values : Z55.val=3 ∨ Z55.val=8 := by
      simpa only [high.zval,List.mem_cons,List.not_mem_nil,or_false] using p.prior.seventh55
    rcases values with three | eight
    · have sourceThree : (rows.getD (base+55) []).getD 6 0=3 := high.zval.symm.trans three
      have ez : Z55=(3 : Fin 19) := Fin.ext three
      have ea : A55=(1 : Fin 2) := Fin.ext
        (high.acut.trans (p.prior.three_cut55 sourceThree))
      have row := high.q56
      rw [ez,ea,Terminal56SixSixteenTwelveFourteenClosed.row56_three_one] at row
      exact ⟨7,Or.inl rfl,row⟩
    · have sourceEight : (rows.getD (base+55) []).getD 6 0=8 := high.zval.symm.trans eight
      have ez : Z55=(8 : Fin 19) := Fin.ext eight
      have ea : A55=(0 : Fin 2) := Fin.ext
        (high.acut.trans (p.prior.eight_cut55 sourceEight))
      have row := high.q56
      rw [ez,ea,Terminal56SixSixteenTwelveFourteenClosed.row56_eight_zero] at row
      exact ⟨16,Or.inr rfl,row⟩
  obtain ⟨s,sourceS,q56seven⟩ := before56
  obtain ⟨R,Rval,q56eight⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 7 hw8 _ q56seven
  change (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,s.val,R.val] at q56eight
  obtain ⟨K,Kcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+57) []).take 7=
    (step 56 ((rows.getD (base+56) []).take 8) K.val).take 7 at out56
  rw [q56eight] at out56
  have image57 : y.val=(R.val+(s.val+1)/10)%10+(s.val+(R.val+K.val)/10)%10 :=
    yval.trans ((take_value _ _ 7 6 (by decide) out56).trans
      (Terminal56SixSixteenTwelveFourteenClosed.coordinate56 s.val R.val K.val))
  have lower57 := source56_lower s.val R.val K.val y.val
    (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ K.isLt) sourceS image57
  have yNine : y.val=9 := by
    rcases yCases with four | nine <;> omega
  have image57Nine : 9=(R.val+(s.val+1)/10)%10+(s.val+(R.val+K.val)/10)%10 :=
    yNine.symm.trans image57
  have chosen56 := source56_ports s.val R.val K.val
    (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ K.isLt) sourceS image57Nine
  have rec56 := actual_cut width rows hc (base+56) (phase_lt base 56 hb (by decide))
    7 hw8 _ q56eight K Kcut
  change highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
    (R.val+K.val)/10 at rec56
  have selected :
      (R.val=2 ∧ highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0) ∨
      (R.val=11 ∧ highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1) := by
    rcases chosen56 with two | eleven
    · exact Or.inl ⟨two.1,rec56.trans two.2⟩
    · exact Or.inr ⟨eleven.1,rec56.trans eleven.2⟩
  exact ⟨s,R,K,A,B,C,D,{
    prior := ⟨c57,d58,e59,f60,p⟩
    later := ⟨y61,t62,z63,v64,u65,a61,b62,c63,d64,later⟩
    width_eight := hw8
    seventh56 := (take_value (rows.getD (base+56) []) [14,12,6,10,16,12,s.val]
      7 6 (by decide) q56seven).symm
    eighth56 := Rval
    source56 := sourceS
    Kcut := Kcut
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    q56 := q56eight
    q57 := by simpa only [yNine] using q57
    q58 := by simpa only [rNine] using q58
    q59 := by simpa only [uEleven] using q59
    q60 := by simpa only [vTwo] using q60
    q61 := q61six
    cut57six := p.ccut.symm.trans ce.1
    cut58six := by simpa only [rNine,Bone] using rec58
    cut59six := p.ecut.symm.trans ce.2
    cut60six := rec60.trans vZero
    cut57seven := Acut.symm.trans Azero
    cut58seven := Bcut.symm.trans Bone
    cut59seven := Ccut.symm.trans Czero
    cut62five := cut62
    selected := selected }⟩

theorem caps_phase56_six_sixteen_twelve_fifteen_incoming_source56_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=15) :
    ((rows.getD (base+56) []).getD 7 0=2 ∧
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0) ∨
    ((rows.getD (base+56) []).getD 7 0=11 ∧
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1) := by
  obtain ⟨s,R,K,A,B,C,D,profile⟩ :=
    caps_phase56_six_sixteen_twelve_fifteen_incoming_profile
      width rows hc base hb h56 h16 h12 h61
  simpa only [profile.eighth56] using profile.selected

#print axioms caps_phase56_six_sixteen_twelve_fifteen_incoming_profile
#print axioms caps_phase56_six_sixteen_twelve_fifteen_incoming_source56_ports
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncoming

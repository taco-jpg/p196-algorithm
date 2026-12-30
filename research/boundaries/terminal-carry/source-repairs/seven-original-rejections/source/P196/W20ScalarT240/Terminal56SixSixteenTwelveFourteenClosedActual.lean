import P196.W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveExact57Actual
import P196.W20ScalarT240.Terminal61EightSixteenFourteenSixthActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev phase_facts := p196TwelveHelper2
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

elab "p196TwelveFourteenExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightSixteenFourteenSixthActual
    `W20ScalarT240.Terminal61EightSixteenFourteenSixth.actual_extend)
private abbrev actual_extend := p196TwelveFourteenExtend

theorem caps_phase56_six_sixteen_twelve_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=14) : False := by
  obtain ⟨c,d,e,f,p⟩ :=
    Terminal56SixSixteenTwelveExact57.caps_phase56_six_sixteen_twelve_exact57_profile
      width rows hc base hb h56 h16 h12
  have ce : c.val=0 ∧ e.val=0 := by
    have ports := p.ports
    rcases ports with h | h | h <;> omega
  obtain ⟨z,a,b,k,high⟩ := p.high
  obtain ⟨j,x,a53,b54,c55,A53,C54,y53,t54,z55,source⟩ := p.prior.prior
  have hw8 : 8≤width := source.prior.original.width_eight
  have history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K := by
    obtain ⟨w,x,l,m,n,o,h⟩ := high.high61
    exact ⟨w,x,k,l,m,n,o,h⟩
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,16,14] := by
    simpa only [ce.1,ce.2] using p.q61
  have later := Terminal61EightSixteenFourteenSixth.caps_phase61_eight_sixteen_fourteen_sixth_values
    width rows hc base hb entry61 history
  have cover61 : (rows.getD (base+61) []).getD 5 0=5 ∨
      (rows.getD (base+61) []).getD 5 0=6 := by
    rcases later with five | six
    · exact Or.inl five.1
    · exact Or.inr six.1
  have q58six : (rows.getD (base+58) []).take 6=[16,18,14,17,1,1] := by
    simpa only [ce.1] using p.q58
  have q59six : (rows.getD (base+59) []).take 6=[15,16,14,13,9,2] := by
    simpa only [ce.1] using p.q59
  have q60six : (rows.getD (base+60) []).take 6=[11,14,10,7,9,5] := by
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
  change (rows.getD (base+58) []).take 7=[16,18,14,17,1,1,r.val] at q58
  change (rows.getD (base+59) []).take 7=[15,16,14,13,9,2,u.val] at q59
  change (rows.getD (base+60) []).take 7=[11,14,10,7,9,5,v.val] at q60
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
    uval.trans ((take_value _ _ 7 6 (by decide) out58).trans (coordinate58 r.val B.val))
  have image60 : v.val=u.val%10+(u.val+C.val)%10 :=
    vval.trans ((take_value _ _ 7 6 (by decide) out59).trans (coordinate59 u.val C.val))
  have image61 : (rows.getD (base+61) []).getD 5 0=
      v.val%10+(5+(v.val+D.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) out60).trans (coordinate60 v.val D.val)
  have rec57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    6 high.width_seven _ q57 A Acut
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    6 high.width_seven _ q59 C Ccut
  have gate57 : (y.val+A.val)/10=0 := rec57.symm.trans (p.ccut.symm.trans ce.1)
  have gate59 : (u.val+C.val)/10=0 := rec59.symm.trans (p.ecut.symm.trans ce.2)
  have selected := incoming_joint y r u v A B C D
    ((rows.getD (base+61) []).getD 5 0)
    gate57 gate59 image58 image59 image60 image61 cover61
  have before56 : ∃ s : Fin 19, (s.val=7 ∨ s.val=16) ∧
      (rows.getD (base+56) []).take 7=[14,12,6,10,16,12,s.val] := by
    have values : z.val=3 ∨ z.val=8 := by
      simpa only [high.zval,List.mem_cons,List.not_mem_nil,or_false] using p.prior.seventh55
    rcases values with three | eight
    · have sourceThree : (rows.getD (base+55) []).getD 6 0=3 := high.zval.symm.trans three
      have ez : z=(3 : Fin 19) := Fin.ext three
      have ea : a=(1 : Fin 2) := Fin.ext
        (high.acut.trans (p.prior.three_cut55 sourceThree))
      have row := high.q56
      rw [ez,ea,row56_three_one] at row
      exact ⟨7,Or.inl rfl,row⟩
    · have sourceEight : (rows.getD (base+55) []).getD 6 0=8 := high.zval.symm.trans eight
      have ez : z=(8 : Fin 19) := Fin.ext eight
      have ea : a=(0 : Fin 2) := Fin.ext
        (high.acut.trans (p.prior.eight_cut55 sourceEight))
      have row := high.q56
      rw [ez,ea,row56_eight_zero] at row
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
    yval.trans ((take_value _ _ 7 6 (by decide) out56).trans (coordinate56 s.val R.val K.val))
  have ports := source56_ports s.val R.val K.val y.val A.val
    (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ K.isLt) sourceS selected image57
  have q56literal : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,16,9] := by
    simpa only [ports.1,ports.2.1] using q56eight
  have sourceHigh : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8=0 :=
    Kcut.symm.trans ports.2.2.1
  have targetHigh : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 :=
    Acut.symm.trans ports.2.2.2
  have facts55 := phase_facts base 55 hb (by decide)
  have facts56 := phase_facts base 56 hb (by decide)
  have edge55 := actual_edge width rows hc (base+55) facts55.1
  have edge56 := actual_edge width rows hc (base+56) facts56.1
  rw [facts55.2.1] at edge55
  rw [facts56.2.1] at edge56
  have previousPhase : base+56-1=base+55 := by omega
  have edgeA : edgeB width (base+56-1) (rows.getD (base+55) [])
      (rows.getD (base+56) [])=true := by
    simpa only [previousPhase] using edge55
  have inlet : leftLow (base+56) (cut (base+56))=leftLow 56 (cut 56) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 8=1 := by
    simpa only [lowCarryAt,q56literal,inlet] using low56_literal
  have physical := edge_ports width (base+56) _ _ edge56
  have i7 : 7<(rows.getD (base+56) []).length := by rw [physical.1]; omega
  have previous : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=9 := by
    rw [highDigitAt_eq _ _ 7 i7,take_value _ _ 8 7 (by decide) q56literal,sourceHigh]
    rfl
  have target : highCarryAt (rows.getD (base+57) [])
      (scalarCarry ((base+56+1)%240)) 7=0 := by
    simpa only [facts56.2.1] using targetHigh
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+56)
    (rows.getD (base+55) []) (rows.getD (base+56) []) (rows.getD (base+57) [])
    edgeA edge56
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    8 (by decide) hw8 low sourceHigh target previous

theorem caps_phase56_six_sixteen_twelve_two_fifths61
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    (rows.getD (base+61) []).getD 4 0∈[15,16] := by
  have cover := Terminal56SixSixteenTwelveExact57.caps_phase56_six_sixteen_twelve_three_fifths61
    width rows hc base hb h56 h16 h12
  have notFourteen : (rows.getD (base+61) []).getD 4 0≠14 := by
    intro fourteen
    exact caps_phase56_six_sixteen_twelve_fourteen_excluded
      width rows hc base hb h56 h16 h12 fourteen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover ⊢
  omega

#print axioms caps_phase56_six_sixteen_twelve_fourteen_excluded
#print axioms caps_phase56_six_sixteen_twelve_two_fifths61
end W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed

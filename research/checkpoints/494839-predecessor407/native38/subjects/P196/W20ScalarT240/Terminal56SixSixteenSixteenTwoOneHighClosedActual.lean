import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosedActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixHighActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196SixFourTenEdge
private abbrev getD_bound := p196SixFourTenBound
private abbrev take_value := p196SixFourTenTakeValue
private abbrev moving_cell := p196SixFourTenMoving
private abbrev actual_forward := p196TwoOneNinthForward
private abbrev actual_cut := p196TwoOneNinthCut
private abbrev actual_extend := p196TwoOneNinthExtend

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤68) :
    edgeB width (base+s) (rows.getD (base+s) []) (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem profile_zero_excluded (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61FourteenEightOneSeventh.OriginalProfile width rows base)
    (high65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1)
    (zero : (rows.getD (base+61) []).getD 6 0=0) : False := by
  obtain ⟨y,A,B,C,D,K,future⟩ := prior.future
  have yZero : y=(0 : Fin 19) := Fin.ext (future.yval.trans zero)
  subst y
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) future.width7
  have gate65 :
      ((Terminal61FourteenEightOneSeventh.row65 0 A B C D).getD 5 0+K.val)/10=1 :=
    (actual_cut width rows hc (base+65) (by omega) 5 hw6
      _ future.q65 K future.kcut).symm.trans high65
  have highSelection := high_ports 0 A B C D K (by simp) gate65
  have aOne : A.val=1 := by
    unfold Selected at highSelection
    omega
  have cut61seven : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1 :=
    future.acut.symm.trans aOne
  obtain ⟨z,v,a0,b0,c0,d0,e0,f0,g0,h0,old⟩ := prior.prior
  have hw10 : 10≤width := old.width_ten
  have hw9 : 9≤width := by omega
  have hw8 : 8≤width := by omega
  have vTen : v.val=10 := by
    rcases old.selected55 with nine | ten
    · have vEq : v=(9 : Fin 19) := Fin.ext nine.1
      have cEq : c0=(1 : Fin 2) := Fin.ext nine.2
      have image := (take_value _ _ 7 6 (by decide) old.q61).symm.trans zero
      rw [vEq,cEq] at image
      have lower := nine_late_positive d0 e0 f0 g0 h0
      omega
    · exact ten.1
  have vEq : v=(10 : Fin 19) := Fin.ext vTen
  subst v
  have cZero : c0.val=0 := by
    rcases old.selected55 with nine | ten
    · omega
    · exact ten.2
  have cEq : c0=(0 : Fin 2) := Fin.ext cZero
  subst c0
  have gate59 :
      ((Terminal56SixSixteenSixteenTwoOneNinth.row59 10 0 d0 e0 f0).getD 7 0+g0.val)/10=0 :=
    (actual_cut width rows hc (base+59) (by omega) 7 hw8
      _ old.q59 g0 old.gcut).symm.trans old.cut59seven
  have lateImage :
      (Terminal56SixSixteenSixteenTwoOneNinth.row61 10 0 d0 e0 f0 g0 h0).getD 6 0=0 :=
    (take_value _ _ 7 6 (by decide) old.q61).symm.trans zero
  obtain ⟨eOne,gZero,hOne,l56,l57,l58,l59,l60⟩ :=
    ten_late_zero d0 e0 f0 g0 h0 gate59 lateImage
  have q56 : (rows.getD (base+56) []).take 9=[14,12,6,10,16,16,5,1,1] :=
    old.q56.trans l56
  have q57 : (rows.getD (base+57) []).take 8=[8,9,7,8,14,12,6,2] :=
    old.q57.trans l57
  have q58 : (rows.getD (base+58) []).take 8=[16,18,14,17,9,5,13,5] :=
    old.q58.trans l58
  have q59 : (rows.getD (base+59) []).take 8=[15,16,14,13,7,15,9,9] :=
    old.q59.trans l59
  have q60 : (rows.getD (base+60) []).take 8=[11,14,10,7,16,10,9,9] :=
    old.q60.trans l60
  have cut57eight : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8=1 :=
    old.ecut.symm.trans eOne
  have cut59eight : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8=0 :=
    old.gcut.symm.trans gZero
  have cut60eight : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 8=1 :=
    old.hcut.symm.trans hOne
  have edge56 := phase_edge width rows hc base hb 56 (by decide)
  have ports56 := edge_ports width (base+56) _ _ edge56
  have i9 : 9<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  have i8 : 8<(rows.getD (base+56) []).length := by omega
  have clock56 : clock (base+56)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance56 : advance (base+56)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have source56 := take_value _ _ 9 8 (by decide) q56
  change (rows.getD (base+56) []).getD 8 0=1 at source56
  have moving56 := moving_cell width (base+56) _ _ edge56 clock56 advance56 8 (by omega)
  rw [highDigitAt_eq _ _ 8 i8,source56,←old.dcut] at moving56
  have highDigit : (1+d0.val)%10=1+d0.val := Nat.mod_eq_of_lt (by
    have bit := d0.isLt
    omega)
  rw [highDigit] at moving56
  have lowBound : lowDigitAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 9≤9 := by
    rw [lowDigitAt_eq _ _ 9 i9]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have rUpper : (rows.getD (base+57) []).getD 8 0≤11 := by
    have bit := d0.isLt
    omega
  have ports61 := edge_ports width (base+61) _ _
    (phase_edge width rows hc base hb 61 (by decide))
  have i61 : 7<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have rec61 := highCarryAt_eq (rows.getD (base+61) []) (scalarCarry (base+61)) 7 i61
  have bound61 := ports61.2.2.2.2.1 8
  rw [cut61seven] at rec61
  have lower61 : 9≤(rows.getD (base+61) []).getD 7 0 := by omega
  obtain ⟨r,rval,wide57⟩ := actual_extend width rows hc (base+57) (by omega)
    8 hw9 [8,9,7,8,14,12,6,2] q57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 9 (by decide) hw9 9 (by decide)
  have image58 : (rows.getD (base+58) []).take 9=
      (step 57 [8,9,7,8,14,12,6,2,r.val] a.val).take 9 := by
    change (rows.getD (base+58) []).take 9=
      (step 57 ((rows.getD (base+57) []).take 9) a.val).take 9 at out57
    simpa only [wide57] using out57
  have gateR : (r.val+a.val)/10=1 :=
    (actual_cut width rows hc (base+57) (by omega) 8 hw9 _ wide57 a acut).symm.trans cut57eight
  obtain ⟨u,uval,wide58⟩ := actual_extend width rows hc (base+58) (by omega)
    8 hw9 [16,18,14,17,9,5,13,5] q58
  have uImage : u.val=next58 r.val a.val :=
    uval.trans ((take_value _ _ 9 8 (by decide) image58).trans (coordinate58 _ _))
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 9 (by decide) hw9 9 (by decide)
  have image59 : (rows.getD (base+59) []).take 9=
      (step 58 [16,18,14,17,9,5,13,5,u.val] b.val).take 9 := by
    change (rows.getD (base+59) []).take 9=
      (step 58 ((rows.getD (base+58) []).take 9) b.val).take 9 at out58
    simpa only [wide58] using out58
  obtain ⟨v,vval,wide59⟩ := actual_extend width rows hc (base+59) (by omega)
    8 hw9 [15,16,14,13,7,15,9,9] q59
  have vImage : v.val=next59 u.val b.val :=
    vval.trans ((take_value _ _ 9 8 (by decide) image59).trans (coordinate59 _ _))
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 9 (by decide) hw9 9 (by decide)
  have image60 : (rows.getD (base+60) []).take 9=
      (step 59 [15,16,14,13,7,15,9,9,v.val] c.val).take 9 := by
    change (rows.getD (base+60) []).take 9=
      (step 59 ((rows.getD (base+59) []).take 9) c.val).take 9 at out59
    simpa only [wide59] using out59
  have gateV : (v.val+c.val)/10=0 :=
    (actual_cut width rows hc (base+59) (by omega) 8 hw9 _ wide59 c ccut).symm.trans cut59eight
  obtain ⟨w,wval,wide60⟩ := actual_extend width rows hc (base+60) (by omega)
    8 hw9 [11,14,10,7,16,10,9,9] q60
  have wImage : w.val=next60 v.val c.val :=
    wval.trans ((take_value _ _ 9 8 (by decide) image60).trans (coordinate60 _ _))
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 9 (by decide) hw9 8 (by decide)
  have image61 : (rows.getD (base+61) []).take 8=
      (step 60 [11,14,10,7,16,10,9,9,w.val] d.val).take 8 := by
    change (rows.getD (base+61) []).take 8=
      (step 60 ((rows.getD (base+60) []).take 9) d.val).take 8 at out60
    simpa only [wide60] using out60
  have gateW : (w.val+d.val)/10=1 :=
    (actual_cut width rows hc (base+60) (by omega) 8 hw9 _ wide60 d dcut).symm.trans cut60eight
  have value61 : (rows.getD (base+61) []).getD 7 0=next61 w.val d.val :=
    (take_value _ _ 8 7 (by decide) image61).trans (coordinate61 _ _)
  have forced := late_one r a b c d
    (by simpa only [rval] using rUpper) gateR
    (by simpa only [vImage,uImage] using gateV)
    (by simpa only [wImage,vImage,uImage] using gateW)
    (by simpa only [value61,wImage,vImage,uImage] using lower61)
  have rEleven : (rows.getD (base+57) []).getD 8 0=11 :=
    rval.symm.trans forced.1
  have cut57nine : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 9=1 :=
    acut.symm.trans forced.2
  rw [rEleven] at moving56
  have dOne : d0.val=1 := by
    have bit := d0.isLt
    omega
  have digitNine : lowDigitAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 9=9 := by omega
  have cut56nine : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9=1 :=
    old.dcut.symm.trans dOne
  let L : Fin 2 := ⟨leftLow (base+56) (cut (base+56)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low9 : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 9=0 := by
    change (norm ((rows.getD (base+56) []).take 9)
      (leftLow (base+56) (cut (base+56)))).2=0
    rw [q56]
    exact low56_nine L
  have sourceBound : (rows.getD (base+56) []).getD 9 0≤18 :=
    getD_bound _ 9 ports56.2.2.1
  rw [lowDigitAt_eq _ _ 9 i9,low9,Nat.add_zero] at digitNine
  have tenthNine : (rows.getD (base+56) []).getD 9 0=9 := by omega
  have rec56 := highCarryAt_eq (rows.getD (base+56) []) (scalarCarry (base+56)) 9 i9
  rw [cut56nine,tenthNine] at rec56
  have bound56 := ports56.2.2.2.2.1 10
  have cut56ten : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 10=1 := by omega
  have low10 : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 10=0 := by
    rw [show 10=9+1 by rfl,lowCarryAt_succ _ _ 9 i9,tenthNine,low9]
  have previous56 : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9=0 := by
    rw [highDigitAt_eq _ _ 9 i9,tenthNine,cut56ten]
  have previousEdge : edgeB width (base+56-1)
      (rows.getD (base+55) []) (rows.getD (base+56) [])=true := by
    simpa only [show base+56-1=base+55 by omega] using
      phase_edge width rows hc base hb 55 (by decide)
  have target57 : highCarryAt (rows.getD (base+57) [])
      (scalarCarry ((base+56+1)%240)) (10-1)=1 := by
    have hn : base+56+1<240 := by omega
    simpa only [Nat.mod_eq_of_lt hn,Nat.add_assoc] using cut57nine
  exact MovingColumnTrap.moving_no_trap width (base+56)
    (rows.getD (base+55) []) (rows.getD (base+56) []) (rows.getD (base+57) [])
    previousEdge edge56
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    clock56 advance56 10 (by decide) hw10 low10 cut56ten target57 previous56

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoOneSeventhEightClosed.OriginalProfile width rows base
  high65 : Terminal65ThirteenEightTenSixHigh.ActualProfile width rows base
  ports : ∃ y : Fin 19, ∃ a b c d k : Fin 2,
    Terminal61FourteenEightOneSeventh.ActualProfile width rows base y a b c d k ∧
    Selected y.val a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 y a b c d).getD 5 0) k.val
  seventh61 : (rows.getD (base+61) []).getD 6 0∈[5,7]
  sixth65 : (rows.getD (base+65) []).getD 5 0∈[9,10,11]

theorem caps_phase56_six_sixteen_sixteen_two_one_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoOneSeventhEightClosed.caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_profile
      width rows hc base hb h56 h16 hSixteen hTwo hOne
  obtain ⟨y,a,b,c,d,k,future⟩ := prior.prior.prior.future
  obtain ⟨w,A,B,C,D,ten⟩ := future.prior65
  have wSix : w.val=6 := ten.wval.trans prior.prior.prior.fifth65
  have q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,6] := by
    simpa only [wSix] using ten.q65
  have high65 := Terminal65ThirteenEightTenSixHigh.caps_phase65_thirteen_eight_ten_six_high_profile
    width rows hc base hb q65
  have domain : y.val∈[0,5,6,7] := by
    simpa only [future.yval] using prior.seventh61
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) future.width7
  have gate65 :
      ((Terminal61FourteenEightOneSeventh.row65 y a b c d).getD 5 0+k.val)/10=1 :=
    (actual_cut width rows hc (base+65) (by omega) 5 hw6
      _ future.q65 k future.kcut).symm.trans high65.cut65_one
  have selected := high_ports y a b c d k domain gate65
  have notZero : (rows.getD (base+61) []).getD 6 0≠0 := by
    intro zero
    exact profile_zero_excluded width rows hc base hb prior.prior.prior high65.cut65_one zero
  have yNonzero : y.val≠0 := by simpa only [future.yval] using notZero
  have selection := selected
  unfold Selected at selection
  have seventh : (rows.getD (base+61) []).getD 6 0∈[5,7] := by
    rw [←future.yval]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have value65 := take_value _ _ 6 5 (by decide) future.q65
  have cBound := c.isLt
  have dBound := d.isLt
  have sixth : (rows.getD (base+65) []).getD 5 0∈[9,10,11] := by
    rw [value65]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact {
    prior := prior
    high65 := high65
    ports := ⟨y,a,b,c,d,k,future,selected⟩
    seventh61 := seventh
    sixth65 := sixth }

theorem caps_phase56_six_sixteen_sixteen_two_one_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1)
    (zero : (rows.getD (base+61) []).getD 6 0=0) : False := by
  have p := caps_phase56_six_sixteen_sixteen_two_one_high_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  have domain := p.seventh61
  simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
  omega

theorem caps_phase56_six_sixteen_sixteen_two_one_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    (rows.getD (base+53) []).getD 8 0=9 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=0 ∧
    (rows.getD (base+61) []).getD 6 0∈[5,7] ∧
    (rows.getD (base+65) []).getD 5 0∈[9,10,11] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 ∧
    (rows.getD (base+69) []).take 4=[12,10,1,2] := by
  have p := caps_phase56_six_sixteen_sixteen_two_one_high_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact ⟨p.prior.prior.ninth53,p.prior.prior.cut53_nine,p.seventh61,p.sixth65,
    p.high65.cut65_one,p.high65.q69⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_one_high_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_zero_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_one_high_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosed

import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosed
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

private theorem profile_eight_excluded (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61FourteenEightOneSeventh.OriginalProfile width rows base)
    (eight : (rows.getD (base+61) []).getD 6 0=8) : False := by
  obtain ⟨y,A,B,C,D,K,future⟩ := prior.future
  have yEight : y=(8 : Fin 19) := Fin.ext (future.yval.trans eight)
  subst y
  have gate63 :
      ((Terminal61FourteenEightOneSeventh.row63 8 A B).getD 6 0+C.val)/10=0 :=
    (actual_cut width rows hc (base+63) (by omega) 6 future.width7
      _ future.q63 C future.ccut).symm.trans prior.cut63_six
  have futureZeros := eight_future_zero A B C gate63
  have cut61seven : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=0 :=
    future.acut.symm.trans futureZeros.1
  have cut63seven : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7=0 :=
    future.ccut.symm.trans futureZeros.2
  obtain ⟨z,v,a0,b0,c0,d0,e0,f0,g0,h0,old⟩ := prior.prior
  have hw10 : 10≤width := old.width_ten
  have hw9 : 9≤width := by omega
  have hw8 : 8≤width := by omega
  have vTen : v.val=10 := by
    rcases old.selected55 with nine | ten
    · have vEq : v=(9 : Fin 19) := Fin.ext nine.1
      have cEq : c0=(1 : Fin 2) := Fin.ext nine.2
      have image := (take_value _ _ 7 6 (by decide) old.q61).symm.trans eight
      rw [vEq,cEq] at image
      have upper := nine_late_small d0 e0 f0 g0 h0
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
  have lateImage :
      (Terminal56SixSixteenSixteenTwoOneNinth.row61 10 0 d0 e0 f0 g0 h0).getD 6 0=8 :=
    (take_value _ _ 7 6 (by decide) old.q61).symm.trans eight
  have selected := ten_late_eight d0 e0 f0 g0 h0 lateImage
  have q56 : (rows.getD (base+56) []).take 9=[14,12,6,10,16,16,5,1,1] :=
    old.q56.trans selected.2.2.1
  have q57 : (rows.getD (base+57) []).take 8=[8,9,7,8,14,12,6,2] :=
    old.q57.trans selected.2.2.2.1
  have q58 : (rows.getD (base+58) []).take 8=[16,18,14,17,9,5,13,4] :=
    old.q58.trans selected.2.2.2.2.1
  have q59 : (rows.getD (base+59) []).take 8=[15,16,14,13,7,15,9,8] :=
    old.q59.trans selected.2.2.2.2.2.1
  have q60 : (rows.getD (base+60) []).take 8=[11,14,10,7,16,10,9,17] :=
    old.q60.trans selected.2.2.2.2.2.2
  have cut57eight : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8=0 :=
    old.ecut.symm.trans selected.1
  have cut59eight : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8=0 :=
    old.gcut.symm.trans selected.2.1
  have edge56 := phase_edge width rows hc base hb 56 (by decide)
  have ports56 := edge_ports width (base+56) _ _ edge56
  have i8 : 8<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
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
  have rPositive : 1≤(rows.getD (base+57) []).getD 8 0 := by omega
  obtain ⟨r,rval,wide57⟩ := actual_extend width rows hc (base+57) (by omega)
    8 hw9 [8,9,7,8,14,12,6,2] q57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 9 (by decide) hw9 9 (by decide)
  have image58 : (rows.getD (base+58) []).take 9=
      (step 57 [8,9,7,8,14,12,6,2,r.val] a.val).take 9 := by
    change (rows.getD (base+58) []).take 9=
      (step 57 ((rows.getD (base+57) []).take 9) a.val).take 9 at out57
    simpa only [wide57] using out57
  have gateR : (r.val+a.val)/10=0 :=
    (actual_cut width rows hc (base+57) (by omega) 8 hw9 _ wide57 a acut).symm.trans cut57eight
  have rLinear : r.val+a.val≤9 := by omega
  have rLower : 1≤r.val := by simpa only [rval] using rPositive
  obtain ⟨u,uval,wide58⟩ := actual_extend width rows hc (base+58) (by omega)
    8 hw9 [16,18,14,17,9,5,13,4] q58
  have uImage : u.val=r.val%10+(r.val+a.val)%10 :=
    uval.trans ((take_value _ _ 9 8 (by decide) image58).trans (coordinate58 _ _))
  have uLower : 2≤u.val := by
    have rm : r.val%10=r.val := Nat.mod_eq_of_lt (by omega)
    have ram : (r.val+a.val)%10=r.val+a.val := Nat.mod_eq_of_lt (by omega)
    rw [rm,ram] at uImage
    omega
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 9 (by decide) hw9 9 (by decide)
  have image59 : (rows.getD (base+59) []).take 9=
      (step 58 [16,18,14,17,9,5,13,4,u.val] b.val).take 9 := by
    change (rows.getD (base+59) []).take 9=
      (step 58 ((rows.getD (base+58) []).take 9) b.val).take 9 at out58
    simpa only [wide58] using out58
  obtain ⟨v,vval,wide59⟩ := actual_extend width rows hc (base+59) (by omega)
    8 hw9 [15,16,14,13,7,15,9,8] q59
  have vImage : v.val=u.val%10+(4+(u.val+b.val)/10)%10 :=
    vval.trans ((take_value _ _ 9 8 (by decide) image59).trans (coordinate59 _ _))
  have vLower : 5≤v.val := by
    rw [vImage]
    exact middle_lower u.val b.val uLower
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ b.isLt)
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 9 (by decide) hw9 9 (by decide)
  have image60 : (rows.getD (base+60) []).take 9=
      (step 59 [15,16,14,13,7,15,9,8,v.val] c.val).take 9 := by
    change (rows.getD (base+60) []).take 9=
      (step 59 ((rows.getD (base+59) []).take 9) c.val).take 9 at out59
    simpa only [wide59] using out59
  have gateV : (v.val+c.val)/10=0 :=
    (actual_cut width rows hc (base+59) (by omega) 8 hw9 _ wide59 c ccut).symm.trans cut59eight
  have vLinear : v.val+c.val≤9 := by omega
  obtain ⟨w,wval,wide60⟩ := actual_extend width rows hc (base+60) (by omega)
    8 hw9 [11,14,10,7,16,10,9,17] q60
  have wImage : w.val=v.val%10+(v.val+c.val)%10 :=
    wval.trans ((take_value _ _ 9 8 (by decide) image60).trans (coordinate60 _ _))
  have wLinear : w.val=2*v.val+c.val := by
    have vm : v.val%10=v.val := Nat.mod_eq_of_lt (by omega)
    have vcm : (v.val+c.val)%10=v.val+c.val := Nat.mod_eq_of_lt (by omega)
    rw [vm,vcm] at wImage
    omega
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 9 (by decide) hw9 8 (by decide)
  have image61 : (rows.getD (base+61) []).take 8=
      (step 60 [11,14,10,7,16,10,9,17,w.val] d.val).take 8 := by
    change (rows.getD (base+61) []).take 8=
      (step 60 ((rows.getD (base+60) []).take 9) d.val).take 8 at out60
    simpa only [wide60] using out60
  have value61 : (rows.getD (base+61) []).getD 7 0=
      (w.val+1)%10+(17+(w.val+d.val)/10)%10 :=
    (take_value _ _ 8 7 (by decide) image61).trans (coordinate61 _ _)
  have lower61 : 9≤(rows.getD (base+61) []).getD 7 0 := by
    rw [value61,wLinear]
    exact last_lower v.val c.val d.val vLower
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) vLinear
  obtain ⟨k,kval,wide61⟩ := actual_extend width rows hc (base+61) (by omega)
    7 hw8 [7,6,8,14,8,1,8] future.q61
  have kLower : 9≤k.val := by simpa only [kval] using lower61
  obtain ⟨e,ecut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 8 (by decide) hw8 8 (by decide)
  have gateK : (k.val+e.val)/10=0 :=
    (actual_cut width rows hc (base+61) (by omega) 7 hw8 _ wide61 e ecut).symm.trans cut61seven
  have kNine : k.val=9 := by omega
  have eZero : e.val=0 := by omega
  have kEq : k=(9 : Fin 19) := Fin.ext kNine
  have eEq : e=(0 : Fin 2) := Fin.ext eZero
  subst k
  subst e
  have wide62 : (rows.getD (base+62) []).take 8=[15,12,17,8,17,2,16,18] := by
    change (rows.getD (base+62) []).take 8=
      (step 61 ((rows.getD (base+61) []).take 8) 0).take 8 at out61
    rw [wide61] at out61
    exact out61.trans row62_nine
  obtain ⟨f,fcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 8 (by decide) hw8 8 (by decide)
  have image63 : (rows.getD (base+63) []).take 8=
      (step 62 [15,12,17,8,17,2,16,18] f.val).take 8 := by
    change (rows.getD (base+63) []).take 8=
      (step 62 ((rows.getD (base+62) []).take 8) f.val).take 8 at out62
    simpa only [wide62] using out62
  have value63 : (rows.getD (base+63) []).getD 7 0=16 :=
    (take_value _ _ 8 7 (by decide) image63).trans (row63_sixteen f)
  have ports63 := edge_ports width (base+63) _ _ (phase_edge width rows hc base hb 63 (by decide))
  have i7 : 7<(rows.getD (base+63) []).length := by rw [ports63.1]; omega
  have recurrence := highCarryAt_eq (rows.getD (base+63) []) (scalarCarry (base+63)) 7 i7
  rw [cut63seven,value63] at recurrence
  omega

theorem caps_phase56_six_sixteen_sixteen_two_one_seventh_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1)
    (eight : (rows.getD (base+61) []).getD 6 0=8) : False := by
  have prior := Terminal61FourteenEightOneSeventh.caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact profile_eight_excluded width rows hc base hb prior eight

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoOneEightClosed.OriginalProfile width rows base
  seventh61 : (rows.getD (base+61) []).getD 6 0∈[0,5,6,7]

theorem caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoOneEightClosed.caps_phase56_six_sixteen_sixteen_two_one_nine_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  have notEight : (rows.getD (base+61) []).getD 6 0≠8 := by
    intro eight
    exact profile_eight_excluded width rows hc base hb prior.prior eight
  have allowed := prior.prior.seventh61
  have seventh : (rows.getD (base+61) []).getD 6 0∈[0,5,6,7] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
    omega
  exact ⟨prior,seventh⟩

theorem caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    (rows.getD (base+53) []).getD 8 0=9 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=0 ∧
    (rows.getD (base+61) []).getD 6 0∈[0,5,6,7] ∧
    (rows.getD (base+65) []).getD 4 0=6 := by
  have p := caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact ⟨p.prior.ninth53,p.prior.cut53_nine,p.seventh61,p.prior.prior.fifth65⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_one_seventh_eight_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_four_sevenths_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosed

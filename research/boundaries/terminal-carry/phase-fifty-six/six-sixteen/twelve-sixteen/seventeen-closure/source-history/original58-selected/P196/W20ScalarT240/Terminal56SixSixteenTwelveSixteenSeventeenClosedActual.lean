import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosed
open ColumnNormalization Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_extend := p196TwelveSixteenExtend
private abbrev actual_cut := p196TwelveHelper6
private abbrev take_value := p196SixtyFiveSixSevenTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ n m l s r : Fin 19, ∃ P Q R K : Fin 2,
    Terminal56SixSixteenTwelveSixteenBackward.ActualProfile
      width rows base n m l s r P Q R K
  width_nine : 9≤width
  ninth55_upper : (rows.getD (base+55) []).getD 8 0≤11
  eighth57_upper : (rows.getD (base+57) []).getD 7 0≤11
  q61 : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,9]
  cut61_seven : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1
  q62 : (rows.getD (base+62) []).take 7=[15,12,17,13,13,18,9]
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7]

theorem caps_phase56_six_sixteen_twelve_sixteen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16)
    (h56eight : (rows.getD (base+56) []).getD 7 0=17) :
    ActualProfile width rows base := by
  obtain ⟨n,m,l,s,r,P,Q,R,K,old⟩ :=
    Terminal56SixSixteenTwelveSixteenBackward.caps_phase56_six_sixteen_twelve_sixteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  have hw9 : 9≤width := old.width_nine
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) hw9
  have r17 : r.val=17 := old.rval.trans h56eight
  obtain ⟨j,y,t,z,a53,sourceData,zval,q54eight,gate53,image54,image55,image56,gate55⟩ :=
    old.backward_data
  have next56seventeen : next56 t n.val P.val Q.val R.val=17 := image56.symm.trans r17
  have mPorts := eighth54_ports y a53.val t z n P Q R
    sourceData gate53 gate55 next56seventeen
  have mCases : m.val=1 ∨ m.val=10 := by
    simpa only [←image54] using mPorts
  have tUpper : t≤16 := source_t_le_sixteen y a53.val t z sourceData
  have selected17 :
      Terminal56SixSixteenTwelveSixteenBackward.Selected
        ((rows.getD (base+55) []).getD 6 0) l.val R.val 17 := by
    simpa only [r17] using old.selected
  have fields := selected_seventeen_fields
    ((rows.getD (base+55) []).getD 6 0) l.val R.val selected17
  have q55eight : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,8,8] := by
    simpa only [fields.1,fields.2.1] using old.q55
  have q56eight : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,s.val,17] := by
    simpa only [r17] using old.q56
  have cut55eight : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=1 :=
    old.Rcut.symm.trans fields.2.2
  have source57 : (rows.getD (base+57) []).getD 6 0=15 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1 := by
    rcases old.source57 with first | second | third
    · omega
    · omega
    · exact third.2
  obtain ⟨y57,r58,u59old,v60old,a57old,b58old,c59old,d60old,incoming⟩ := old.prior
  obtain ⟨b62old,d64old,low⟩ := incoming.later
  have y57fifteen : y57.val=15 := incoming.yval.trans source57.1
  have r58twelve : r58.val=12 := by
    rcases incoming.branches with first | second <;> omega
  have q57seven : (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,15] := by
    simpa only [y57fifteen] using incoming.q57
  have q58seven : (rows.getD (base+58) []).take 7=[16,18,14,17,1,2,12] := by
    simpa only [r58twelve] using incoming.q58
  have q59seven : (rows.getD (base+59) []).take 7=[15,16,14,13,9,3,5] := by
    simpa only [incoming.seventh59] using incoming.q59
  have q60seven : (rows.getD (base+60) []).take 7=[11,14,10,7,9,7,10] := by
    simpa only [incoming.seventh60] using incoming.q60
  obtain ⟨u54,u54val,wide54⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 8 hw9 _ q54eight
  have q54nine : (rows.getD (base+54) []).take 9=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m.val,u54.val] := by
    simpa only [List.append_assoc] using wide54
  obtain ⟨u55,u55val,q55nine⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 8 hw9 _ q55eight
  change (rows.getD (base+55) []).take 9=[7,6,3,5,8,6,8,8,u55.val] at q55nine
  obtain ⟨u56,u56val,q56nine⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 8 hw9 _ q56eight
  change (rows.getD (base+56) []).take 9=
    [14,12,6,10,16,12,s.val,17,u56.val] at q56nine
  obtain ⟨u57,u57val,q57eight⟩ := actual_extend width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 7 hw8 _ q57seven
  change (rows.getD (base+57) []).take 8=[8,9,7,8,10,10,15,u57.val] at q57eight
  obtain ⟨A54,cut54nine,forward54⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 54 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  rw [q54nine] at forward54
  have observed55 := take_value _ _ 9 8 (by decide) forward54
  have image55ninth : u55.val=
      (u54.val+(m.val+(t+1)/10)/10)%10+(m.val+(u54.val+A54.val)/10)%10 :=
    u55val.trans (observed55.trans (coordinate54_ninth j t m.val u54.val A54.val))
  have upper55 : u55.val≤11 := by
    rw [image55ninth]
    exact ninth55_le_eleven t m.val u54.val A54.val tUpper mCases
      (Nat.le_of_lt_succ u54.isLt) (Nat.le_of_lt_succ A54.isLt)
  obtain ⟨A55,cut55nine,forward55⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 55 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  rw [q55nine] at forward55
  have observed56 := take_value _ _ 9 8 (by decide) forward55
  have image56ninth : u56.val=out56 u55.val A55.val := by
    exact u56val.trans (observed56.trans (coordinate55_ninth u55.val A55.val))
  have rec55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    8 hw9 _ q55nine A55 cut55nine
  have gate55ninth : (u55.val+A55.val)/10=1 := rec55.symm.trans cut55eight
  obtain ⟨A56,cut56nine,forward56⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 56 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  rw [q56nine] at forward56
  have observed57 := take_value _ _ 8 7 (by decide) forward56
  have image57eighth : u57.val=out57 u55.val A55.val A56.val := by
    have cell := u57val.trans
      (observed57.trans (coordinate56_eighth s.val u56.val A56.val old.source56))
    simpa only [image56ninth,out57] using cell
  have upper57 : u57.val≤11 := by
    rw [image57eighth]
    exact eighth57_le_eleven u55 A55 A56 upper55 gate55ninth
  obtain ⟨u58,u58val,q58eight⟩ := actual_extend width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 7 hw8 _ q58seven
  change (rows.getD (base+58) []).take 8=[16,18,14,17,1,2,12,u58.val] at q58eight
  obtain ⟨u59,u59val,q59eight⟩ := actual_extend width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 7 hw8 _ q59seven
  change (rows.getD (base+59) []).take 8=[15,16,14,13,9,3,5,u59.val] at q59eight
  obtain ⟨u60,u60val,q60eight⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 7 hw8 _ q60seven
  change (rows.getD (base+60) []).take 8=[11,14,10,7,9,7,10,u60.val] at q60eight
  obtain ⟨u61,u61val,q61seven⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 6 hw7 _ low.q61
  change (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,u61.val] at q61seven
  obtain ⟨A57,cut57eight,forward57⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 57 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q57eight] at forward57
  have observed58 := take_value _ _ 8 7 (by decide) forward57
  have image58eighth : u58.val=out58 u57.val A57.val :=
    u58val.trans (observed58.trans (coordinate57_eighth u57.val A57.val))
  obtain ⟨A58,cut58eight,forward58⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 58 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q58eight] at forward58
  have observed59 := take_value _ _ 8 7 (by decide) forward58
  have image59eighth : u59.val=out59 u57.val A57.val A58.val := by
    have cell := u59val.trans (observed59.trans (coordinate58_eighth u58.val A58.val))
    simpa only [image58eighth,out59] using cell
  obtain ⟨A59,cut59eight,forward59⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 59 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q59eight] at forward59
  have observed60 := take_value _ _ 8 7 (by decide) forward59
  have image60eighth : u60.val=out60 u57.val A57.val A58.val A59.val := by
    have cell := u60val.trans (observed60.trans (coordinate59_eighth u59.val A59.val))
    simpa only [image59eighth,out60] using cell
  obtain ⟨A60,cut60eight,forward60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  rw [q60eight] at forward60
  have observed61 := take_value _ _ 7 6 (by decide) forward60
  have image61seventh : u61.val=out61 u57.val A57.val A58.val A59.val A60.val := by
    have cell := u61val.trans (observed61.trans (coordinate60_seventh u60.val A60.val))
    simpa only [image60eighth,out61] using cell
  have rec57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    7 hw8 _ q57eight A57 cut57eight
  have gate57 : (u57.val+A57.val)/10=1 := rec57.symm.trans source57.2
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    7 hw8 _ q59eight A59 cut59eight
  have gate59 : (out59 u57.val A57.val A58.val+A59.val)/10=0 := by
    rw [←image59eighth]
    exact rec59.symm.trans incoming.cut59_seven
  obtain ⟨A61,cut61seven,forward61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have rec61 := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
    6 hw7 _ q61seven A61 cut61seven
  have gate61 :
      (out61 u57.val A57.val A58.val A59.val A60.val+A61.val)/10=1 := by
    rw [←image61seventh]
    exact rec61.symm.trans low.cut61six
  have forced := seventh61_forced u57 A57 A58 A59 A60 A61
    upper57 gate57 gate59 gate61
  have u61nine : u61.val=9 := image61seventh.trans forced.1
  have q61literal : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,9] := by
    simpa only [u61nine] using q61seven
  have cut61one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1 :=
    cut61seven.symm.trans forced.2
  have image62 : (rows.getD (base+62) []).take 7=
      (step 61 [7,6,8,16,16,8,9] 1).take 7 := by
    simpa only [q61literal,forced.2] using forward61
  have q62 : (rows.getD (base+62) []).take 7=[15,12,17,13,13,18,9] :=
    image62.trans row62_literal
  obtain ⟨A62,cut62seven,forward62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q63 : (rows.getD (base+63) []).take 7=row63 A62 := by
    simpa only [q62,row63] using forward62
  obtain ⟨A63,cut63seven,forward63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q64 : (rows.getD (base+64) []).take 7=row64 A62 A63 := by
    simpa only [q63,row64] using forward63
  have rec63 := actual_cut width rows hc (base+63) (phase_lt base 63 hb (by decide))
    6 hw7 _ q63 A63 cut63seven
  have gate63 : ((row63 A62).getD 6 0+A63.val)/10=1 :=
    rec63.symm.trans low.cut63six
  obtain ⟨A64,cut64seven,forward64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65 : (rows.getD (base+65) []).take 6=row65 A62 A63 A64 := by
    simpa only [q64,row65] using forward64
  have q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7] :=
    image65.trans (sixth65_forced A62 A63 A64 gate63)
  exact {
    prior := ⟨n,m,l,s,r,P,Q,R,K,old⟩
    width_nine := hw9
    ninth55_upper := by simpa only [u55val] using upper55
    eighth57_upper := by simpa only [u57val] using upper57
    q61 := q61literal
    cut61_seven := cut61one
    q62 := q62
    q65 := q65 }

theorem caps_phase56_six_sixteen_twelve_sixteen_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16)
    (h56eight : (rows.getD (base+56) []).getD 7 0=17) : False := by
  have p := caps_phase56_six_sixteen_twelve_sixteen_seventeen_profile
    width rows hc base hb h56 h16 h12 h61 h56eight
  exact Terminal65ThirteenEightFourteenSixSevenClosed.
    caps_phase65_thirteen_eight_fourteen_six_seven_excluded width rows hc base hb p.q65

#print axioms caps_phase56_six_sixteen_twelve_sixteen_seventeen_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_seventeen_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosed

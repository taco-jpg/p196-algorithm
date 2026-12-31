import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNextAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncomingActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNext
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_extend := p196TwelveSixteenExtend
private abbrev actual_cut := p196LateLowerCut
private abbrev take_value := p196SixtyFiveSixEightTakeValue

private theorem source53_ninth (j : Fin 2) (w : Nat) :
    (source53 j++[w]).getD 8 0=w := by
  have hj := j.isLt
  have choice : j.val=0 ∨ j.val=1 := by omega
  rcases choice with zero | one
  · have e : j=(0 : Fin 2) := Fin.ext zero
    rw [e]
    rfl
  · have e : j=(1 : Fin 2) := Fin.ext one
    rw [e]
    rfl

private theorem source54_ninth (j : Fin 2) (t : Nat) :
    (source54 j++[t]).getD 8 0=t := by
  have hj := j.isLt
  have choice : j.val=0 ∨ j.val=1 := by omega
  rcases choice with zero | one
  · have e : j=(0 : Fin 2) := Fin.ext zero
    rw [e]
    rfl
  · have e : j=(1 : Fin 2) := Fin.ext one
    rw [e]
    rfl

private theorem nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,9])
    (high61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1)
    (high63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1) : False := by
  obtain ⟨a,acut,out61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have aOne : a.val=1 := acut.trans high61
  have image62 : (rows.getD (base+62) []).take 7=
      (step 61 [7,6,8,16,16,8,9] 1).take 7 := by
    simpa only [entry,aOne] using out61
  have q62 : (rows.getD (base+62) []).take 7=[15,12,17,13,13,18,9] :=
    image62.trans Terminal56SixSixteenTwelveSixteenSeventeenClosed.row62_literal
  obtain ⟨b,bcut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q63 : (rows.getD (base+63) []).take 7=
      Terminal56SixSixteenTwelveSixteenSeventeenClosed.row63 b := by
    simpa only [q62,Terminal56SixSixteenTwelveSixteenSeventeenClosed.row63] using out62
  obtain ⟨c,ccut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have rec63 := actual_cut width rows hc (base+63) (phase_lt base 63 hb (by decide))
    6 hw7 _ q63 c ccut
  have gate63 :
      ((Terminal56SixSixteenTwelveSixteenSeventeenClosed.row63 b).getD 6 0+c.val)/10=1 :=
    rec63.symm.trans high63
  have q64 : (rows.getD (base+64) []).take 7=
      Terminal56SixSixteenTwelveSixteenSeventeenClosed.row64 b c := by
    simpa only [q63,Terminal56SixSixteenTwelveSixteenSeventeenClosed.row64] using out63
  obtain ⟨d,dcut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have q65 : (rows.getD (base+65) []).take 6=
      Terminal56SixSixteenTwelveSixteenSeventeenClosed.row65 b c d := by
    simpa only [q64,Terminal56SixSixteenTwelveSixteenSeventeenClosed.row65] using out64
  have literal65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7] :=
    q65.trans (Terminal56SixSixteenTwelveSixteenSeventeenClosed.sixth65_forced b c d gate63)
  exact Terminal65ThirteenEightFourteenSixSevenClosed.caps_phase65_thirteen_eight_fourteen_six_seven_excluded
    width rows hc base hb literal65

private theorem ten_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,10])
    (zero61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=0)
    (high63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1) : False := by
  obtain ⟨a,acut,out61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have aZero : a.val=0 := acut.trans zero61
  have q62 : (rows.getD (base+62) []).take 7=row62ten 0 := by
    simpa only [entry,aZero,row62ten] using out61
  obtain ⟨b,bcut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q63 : (rows.getD (base+63) []).take 7=row63ten 0 b := by
    simpa only [q62,row63ten] using out62
  obtain ⟨c,ccut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have rec63 := actual_cut width rows hc (base+63) (phase_lt base 63 hb (by decide))
    6 hw7 _ q63 c ccut
  have gate63 : ((row63ten 0 b).getD 6 0+c.val)/10=1 := rec63.symm.trans high63
  have q64 : (rows.getD (base+64) []).take 7=row64ten 0 b c := by
    simpa only [q63,row64ten] using out63
  obtain ⟨d,dcut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have q65 : (rows.getD (base+65) []).take 6=row65ten 0 b c d := by
    simpa only [q64,row65ten] using out64
  exact Terminal65ThirteenEightFourteenSixSevenClosed.caps_phase65_thirteen_eight_fourteen_six_seven_excluded
    width rows hc base hb (q65.trans (ten_zero65 b c d gate63))

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 2) (w : Fin 19) (a b c d e f g h k B C D : Fin 2) : Prop where
  prior : Terminal56SixSixteenTwelveSixteenThirteenIncoming.ActualProfile width rows base
  width_nine : 9≤width
  wval : w.val=(rows.getD (base+53) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 9
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9
  ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8
  fcut : f.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 8
  gcut : g.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8
  hcut : h.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 8
  kcut : k.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  Bcut : B.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  selected : (w.val=10 ∧ a.val=1 ∧ c.val=1) ∨
    (w.val=13 ∧ a.val=0 ∧ c.val=0)
  q53 : (rows.getD (base+53) []).take 9=source53 j++[w.val]
  q54 : (rows.getD (base+54) []).take 9=source54 j++[out54 w.val a.val]
  q55 : (rows.getD (base+55) []).take 9=[7,6,3,5,8,6,8,6,out55 w.val a.val]
  q56 : (rows.getD (base+56) []).take 9=[14,12,6,10,16,12,16,13,out56 w.val a.val c.val]
  q57 : (rows.getD (base+57) []).take 8=[8,9,7,8,10,10,11,7]
  q58 : (rows.getD (base+58) []).take 8=[16,18,14,17,1,2,3,15]
  q59 : (rows.getD (base+59) []).take 8=[15,16,14,13,9,3,5,9]
  q60 : (rows.getD (base+60) []).take 8=[11,14,10,7,9,7,10,18]
  q61 : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,10]
  q62 : (rows.getD (base+62) []).take 7=row62ten 1
  q63 : (rows.getD (base+63) []).take 7=row63ten 1 B
  q64 : (rows.getD (base+64) []).take 7=row64ten 1 B 1
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]
  e_zero : e.val=0
  g_zero : g.val=0
  k_one : k.val=1
  C_one : C.val=1
  cut58_seven : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7=1
  cut60_seven : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    ∃ j : Fin 2, ∃ w : Fin 19, ∃ a b c d e f g h k B C D : Fin 2,
      ActualProfile width rows base j w a b c d e f g h k B C D := by
  have prior := Terminal56SixSixteenTwelveSixteenThirteenIncoming.caps_phase56_six_sixteen_twelve_sixteen_source_profile
    width rows hc base hb h56 h16 h12 h61
  obtain ⟨n,m,l,s,r,P,Qc,R,K,backward⟩ := prior.prior
  have r13 : r.val=13 := backward.rval.trans
    (Terminal56SixSixteenTwelveSixteenThirteenIncoming.caps_phase56_six_sixteen_twelve_sixteen_thirteen_forced
      width rows hc base hb h56 h16 h12 h61)
  have fields : (rows.getD (base+55) []).getD 6 0=8 ∧ l.val=6 ∧ R.val=1 := by
    have selected := backward.selected
    unfold Terminal56SixSixteenTwelveSixteenBackward.Selected at selected
    rcases selected with first | second | third <;> omega
  have q55eight : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,8,6] := by
    simpa only [fields.1,fields.2.1] using backward.q55
  have source57 : (rows.getD (base+57) []).getD 6 0=11 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 := by
    rcases backward.source57 with first | second | third
    · omega
    · exact second.2
    · omega
  obtain ⟨y57,r58,u59old,v60old,A57old,B58old,C59old,D60old,incoming⟩ := backward.prior
  obtain ⟨B62old,D64old,low⟩ := incoming.later
  have y57eleven : y57.val=11 := incoming.yval.trans source57.1
  have r58three : r58.val=3 := by
    rcases incoming.branches with first | second <;> omega
  have q57seven : (rows.getD (base+57) []).take 7=[8,9,7,8,10,10,11] := by
    simpa only [y57eleven] using incoming.q57
  have q58seven : (rows.getD (base+58) []).take 7=[16,18,14,17,1,2,3] := by
    simpa only [r58three] using incoming.q58
  have q59seven : (rows.getD (base+59) []).take 7=[15,16,14,13,9,3,5] := by
    simpa only [incoming.seventh59] using incoming.q59
  have q60seven : (rows.getD (base+60) []).take 7=[11,14,10,7,9,7,10] := by
    simpa only [incoming.seventh60] using incoming.q60
  have hw9 : 9≤width := backward.width_nine
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) hw9
  obtain ⟨j,q53eight⟩ : ∃ j : Fin 2, (rows.getD (base+53) []).take 8=source53 j := by
    rcases prior.source53 with first | second
    · exact ⟨0,first⟩
    · exact ⟨1,second⟩
  obtain ⟨w,wval,q53nine⟩ := actual_extend width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 8 hw9 _ q53eight
  obtain ⟨a,acut,forward53⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 53 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  have rec53 := actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
    8 hw9 _ q53nine a acut
  rw [source53_ninth] at rec53
  have gate53 : (w.val+a.val)/10=1 := rec53.symm.trans prior.cut53_eight
  rw [q53nine] at forward53
  have q54eight : (rows.getD (base+54) []).take 8=source54 j := by
    have cropped := congrArg (List.take 8) forward53
    have image : (rows.getD (base+54) []).take 8=
        (step 53 (source53 j++[w.val]) a.val).take 8 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 8≤9)] using cropped
    exact image.trans (row54_prefix j w a gate53)
  obtain ⟨t,tval,q54nine⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 8 hw9 _ q54eight
  have observed54 := take_value _ _ 9 8 (by decide) forward53
  have image54 : t.val=out54 w.val a.val :=
    tval.trans (observed54.trans (coordinate53 j w.val a.val))
  obtain ⟨u,uval,q55nine⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 8 hw9 _ q55eight
  change (rows.getD (base+55) []).take 9=[7,6,3,5,8,6,8,6,u.val] at q55nine
  obtain ⟨b,bcut,forward54⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 54 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  have rec54 := actual_cut width rows hc (base+54) (phase_lt base 54 hb (by decide))
    8 hw9 _ q54nine b bcut
  rw [source54_ninth] at rec54
  have gate54raw : (t.val+b.val)/10=0 := rec54.symm.trans prior.cut54_eight
  rw [q54nine] at forward54
  have observed55 := take_value _ _ 9 8 (by decide) forward54
  have image55 : u.val=out55 w.val a.val := by
    have cell := uval.trans (observed55.trans (coordinate54 j t.val b.val gate54raw))
    simpa only [image54,out55] using cell
  obtain ⟨c,ccut,forward55⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 55 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  have rec55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    8 hw9 _ q55nine c ccut
  have gate55raw : (u.val+c.val)/10=1 := rec55.symm.trans prior.cut55_eight
  rw [q55nine] at forward55
  have q56eight : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,16,13] := by
    have cropped := congrArg (List.take 8) forward55
    have image : (rows.getD (base+56) []).take 8=
        (step 55 [7,6,3,5,8,6,8,6,u.val] c.val).take 8 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 8≤9)] using cropped
    exact image.trans (row56_prefix u c gate55raw)
  obtain ⟨v,vval,q56nine⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 8 hw9 _ q56eight
  change (rows.getD (base+56) []).take 9=[14,12,6,10,16,12,16,13,v.val] at q56nine
  have observed56 := take_value _ _ 9 8 (by decide) forward55
  have image56 : v.val=out56 w.val a.val c.val := by
    have cell := vval.trans (observed56.trans (coordinate55 u.val c.val))
    simpa only [image55,out56] using cell
  obtain ⟨w57,w57val,q57eight⟩ := actual_extend width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 7 hw8 _ q57seven
  change (rows.getD (base+57) []).take 8=[8,9,7,8,10,10,11,w57.val] at q57eight
  obtain ⟨d,dcut,forward56⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 56 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  rw [q56nine] at forward56
  have observed57 := take_value _ _ 8 7 (by decide) forward56
  have cell57 := w57val.trans (observed57.trans (coordinate56 v.val d.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ d.isLt)))
  have lower57 : 3≤w57.val := by omega
  have image57 : w57.val=out57 w.val a.val c.val d.val := by
    simpa only [image56,out57] using cell57
  obtain ⟨x58,x58val,q58eight⟩ := actual_extend width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 7 hw8 _ q58seven
  change (rows.getD (base+58) []).take 8=[16,18,14,17,1,2,3,x58.val] at q58eight
  obtain ⟨y59,y59val,q59eight⟩ := actual_extend width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 7 hw8 _ q59seven
  change (rows.getD (base+59) []).take 8=[15,16,14,13,9,3,5,y59.val] at q59eight
  obtain ⟨z60,z60val,q60eight⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 7 hw8 _ q60seven
  change (rows.getD (base+60) []).take 8=[11,14,10,7,9,7,10,z60.val] at q60eight
  obtain ⟨s61,s61val,q61seven⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 6 hw7 _ low.q61
  change (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,s61.val] at q61seven
  obtain ⟨e,ecut,forward57⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 57 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q57eight] at forward57
  have observed58 := take_value _ _ 8 7 (by decide) forward57
  have image58 : x58.val=out58 w57.val e.val :=
    x58val.trans (observed58.trans (coordinate57 w57.val e.val))
  obtain ⟨f,fcut,forward58⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 58 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q58eight] at forward58
  have observed59 := take_value _ _ 8 7 (by decide) forward58
  have image59 : y59.val=out59 w57.val e.val f.val := by
    have cell := y59val.trans (observed59.trans (coordinate58 x58.val f.val
      (Nat.le_of_lt_succ x58.isLt) (Nat.le_of_lt_succ f.isLt)))
    simpa only [image58,out59] using cell
  obtain ⟨g,gcut,forward59⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 59 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  rw [q59eight] at forward59
  have observed60 := take_value _ _ 8 7 (by decide) forward59
  have image60 : z60.val=out60 w57.val e.val f.val g.val := by
    have cell := z60val.trans (observed60.trans (coordinate59 y59.val g.val))
    simpa only [image59,out60] using cell
  obtain ⟨h,hcut,forward60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  rw [q60eight] at forward60
  have observed61 := take_value _ _ 7 6 (by decide) forward60
  have image61 : s61.val=out61 w57.val e.val f.val g.val h.val := by
    have cell := s61val.trans (observed61.trans (coordinate60 z60.val h.val
      (Nat.le_of_lt_succ z60.isLt) (Nat.le_of_lt_succ h.isLt)))
    simpa only [image60,out61] using cell
  have rec57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    7 hw8 _ q57eight e ecut
  have gate57 : (w57.val+e.val)/10=0 := rec57.symm.trans source57.2
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    7 hw8 _ q59eight g gcut
  have gate59 : (out59 w57.val e.val f.val+g.val)/10=0 := by
    rw [←image59]
    exact rec59.symm.trans incoming.cut59_seven
  obtain ⟨k,kcut,forward61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have rec61 := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
    6 hw7 _ q61seven k kcut
  have gate61 : (out61 w57.val e.val f.val g.val h.val+k.val)/10=1 := by
    rw [←image61]
    exact rec61.symm.trans low.cut61six
  have raw := tail_selection w57 e f g h k lower57 gate57 gate59 gate61
  have tail :
      out61 w57.val e.val f.val g.val h.val=10 ∧ w57.val=7 ∧ e.val=0 ∧
      out58 w57.val e.val=15 ∧ out59 w57.val e.val f.val=9 ∧ g.val=0 ∧
      out60 w57.val e.val f.val g.val=18 := by
    rcases raw with nine | ten
    · have sNine : s61.val=9 := image61.trans nine.1
      have literal61 : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,9] := by
        simpa only [sNine] using q61seven
      exact False.elim (nine_high_excluded width rows hc base hb hw7 literal61
        (kcut.symm.trans nine.2) low.cut63six)
    · exact ten
  rcases tail with ⟨modelTen,w57seven,eZero,modelFifteen,modelNine,gZero,modelEighteen⟩
  have sTen : s61.val=10 := image61.trans modelTen
  have xFifteen : x58.val=15 := image58.trans modelFifteen
  have yNine : y59.val=9 := image59.trans modelNine
  have zEighteen : z60.val=18 := image60.trans modelEighteen
  have literal61 : (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,10] := by
    simpa only [sTen] using q61seven
  have kOne : k.val=1 := by
    by_cases zero : k.val=0
    · exact False.elim (ten_zero_excluded width rows hc base hb hw7 literal61
        (kcut.symm.trans zero) low.cut63six)
    · have bound := k.isLt
      omega
  have q62 : (rows.getD (base+62) []).take 7=row62ten 1 := by
    simpa only [literal61,kOne,row62ten] using forward61
  obtain ⟨B,Bcut,forward62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q63 : (rows.getD (base+63) []).take 7=row63ten 1 B := by
    simpa only [q62,row63ten] using forward62
  obtain ⟨C,Ccut,forward63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have q64 : (rows.getD (base+64) []).take 7=row64ten 1 B C := by
    simpa only [q63,row64ten] using forward63
  obtain ⟨D,Dcut,forward64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have q65 : (rows.getD (base+65) []).take 6=row65ten 1 B C D := by
    simpa only [q64,row65ten] using forward64
  have image65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,8+C.val] :=
    q65.trans (ten_one65 B C D)
  have COne : C.val=1 := by
    by_cases zero : C.val=0
    · have forbidden : (rows.getD (base+65) []).take 6=[5,13,8,14,16,8] := by
        simpa only [zero,Nat.add_zero] using image65
      exact False.elim
        (Terminal65ThirteenEightFourteenSixEightClosed.caps_phase65_thirteen_eight_fourteen_six_eight_excluded
          width rows hc base hb forbidden)
    · have bound := C.isLt
      omega
  have CEq : C=(1 : Fin 2) := Fin.ext COne
  have literal65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9] := by
    simpa only [COne] using image65
  have gate54 : (out54 w.val a.val+b.val)/10=0 := by
    simpa only [image54] using gate54raw
  have gate55 : (out55 w.val a.val+c.val)/10=1 := by
    simpa only [image55] using gate55raw
  have early := early_selected w a b c d gate53 gate54 gate55 (image57.symm.trans w57seven)
  have selected : (w.val=10 ∧ a.val=1 ∧ c.val=1) ∨
      (w.val=13 ∧ a.val=0 ∧ c.val=0) := by
    rcases early with first | second
    · exact Or.inl ⟨first.1,first.2.1,first.2.2.1⟩
    · exact Or.inr ⟨second.1,second.2.1,second.2.2.1⟩
  have rec58 := actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
    7 hw8 _ q58eight f fcut
  change highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7=
    (x58.val+f.val)/10 at rec58
  have high58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7=1 := by
    have bound := f.isLt
    omega
  have rec60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    7 hw8 _ q60eight h hcut
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=
    (z60.val+h.val)/10 at rec60
  have high60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1 := by
    have bound := h.isLt
    omega
  exact ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,{
    prior := prior
    width_nine := hw9
    wval := wval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    kcut := kcut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    selected := selected
    q53 := q53nine
    q54 := by simpa only [image54] using q54nine
    q55 := by simpa only [image55] using q55nine
    q56 := by simpa only [image56] using q56nine
    q57 := by simpa only [w57seven] using q57eight
    q58 := by simpa only [xFifteen] using q58eight
    q59 := by simpa only [yNine] using q59eight
    q60 := by simpa only [zEighteen] using q60eight
    q61 := literal61
    q62 := q62
    q63 := q63
    q64 := by simpa only [CEq] using q64
    q65 := literal65
    e_zero := eZero
    g_zero := gZero
    k_one := kOne
    C_one := COne
    cut58_seven := high58
    cut60_seven := high60 }⟩

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_ninth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    (rows.getD (base+53) []).getD 8 0∈[10,13] := by
  obtain ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,p⟩ :=
    caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
      width rows hc base hb h56 h16 h12 h61
  have values : w.val=10 ∨ w.val=13 := by
    rcases p.selected with first | second
    · exact Or.inl first.1
    · exact Or.inr second.1
  simpa only [p.wval,List.mem_cons,List.not_mem_nil,or_false] using values

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    (rows.getD (base+61) []).take 7=[7,6,8,16,16,8,10] ∧
    (rows.getD (base+65) []).take 6=[5,13,8,14,16,9] ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7=1 ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7=1 ∧
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1 := by
  obtain ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,p⟩ :=
    caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
      width rows hc base hb h56 h16 h12 h61
  exact ⟨p.q61,p.q65,p.kcut.symm.trans p.k_one,p.Ccut.symm.trans p.C_one,
    p.cut58_seven,p.cut60_seven⟩

#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_ninth_values
#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_ports
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNext

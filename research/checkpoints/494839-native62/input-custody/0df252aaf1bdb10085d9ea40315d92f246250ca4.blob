import Lean
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardActual
import P196.W20ScalarT240.Terminal53FiveSixSevenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosed
open ColumnNormalization Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveFourForward52" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.actual_forward)
private abbrev actual_forward52 := p196TwelveFourForward52
private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6
private abbrev actual_extend := p196TwelveSixteenExtend

private theorem source54_seventh (j : Fin 3) (t m : Nat) :
    (Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m]).getD 6 0=t := by
  by_cases h0 : j.val=0
  · simp [Terminal56SixSixteenSixthSource.source54,h0]
  · by_cases h1 : j.val=1
    · simp [Terminal56SixSixteenSixthSource.source54,h0,h1]
    · simp [Terminal56SixSixteenSixthSource.source54,h0,h1]

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ n m l s r : Fin 19, ∃ P Q R K : Fin 2,
    Terminal56SixSixteenTwelveSixteenBackward.ActualProfile
      width rows base n m l s r P Q R K
  incoming52 : Terminal53FiveSixSevenIncoming.ActualProfile rows base
  width_ten : 10≤width
  q53 : (rows.getD (base+53) []).take 8=[12,10,5,6,7,5,1,4]
  q54 : (rows.getD (base+54) []).take 8=[5,1,11,12,14,10,2,9]
  q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,3,12]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,7,4]
  ninth53_upper : (rows.getD (base+53) []).getD 8 0≤14
  eighth57_lower : 10≤(rows.getD (base+57) []).getD 7 0
  cut57_seven : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0

theorem caps_phase56_six_sixteen_twelve_sixteen_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16)
    (h56eight : (rows.getD (base+56) []).getD 7 0=4) :
    ActualProfile width rows base := by
  obtain ⟨n,m,l,s,r,P,Q,R,K,old⟩ :=
    Terminal56SixSixteenTwelveSixteenBackward.caps_phase56_six_sixteen_twelve_sixteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  have hw9 : 9≤width := old.width_nine
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) hw9
  have r4 : r.val=4 := old.rval.trans h56eight
  obtain ⟨j,y,t,z,a53,table,zval,q54old,gate53old,image54old,image55old,image56old,gate55old⟩ :=
    old.backward_data
  have next56four : next56 t n.val P.val Q.val R.val=4 := image56old.symm.trans r4
  have selected := four_incoming y a53.val t z n P Q R
    table gate53old gate55old next56four
  change y=1 ∧ a53.val=0 ∧ t=2 ∧ z=3 ∧ n.val=4 ∧ P.val=1 ∧ Q.val=1 ∧ R.val=0 at selected
  rcases selected with ⟨y1,a0,t2,z3,n4,p1,q1,r0⟩
  have observed54 := take_value _ _ 8 6 (by decide) q54old
  have tActual : (rows.getD (base+54) []).getD 6 0=2 :=
    observed54.trans ((source54_seventh j t m.val).trans t2)
  obtain ⟨j0,x0,a0old,b0old,c0old,A0old,C0old,y0,t0,z0,history⟩ := old.origins.prior
  have source := history.prior
  have t0two : t0=2 := source.tval.trans tActual
  have origin : j0.val=1 ∧ x0.val=5 ∧ y0=1 := by
    rcases history.selected with middle | outer
    · have image := middle.2.2
      simp only [Terminal56SixSixteenTwelveThreeSevenths.MiddleImage,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at image
      exact ⟨middle.1,middle.2.1,by omega⟩
    · have image := outer.2.2
      simp only [Terminal56SixSixteenTwelveThreeSevenths.OuterImage,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at image
      omega
  have ej0 : j0=(1 : Fin 3) := Fin.ext origin.1
  have q53seven : (rows.getD (base+53) []).take 7=[12,10,5,6,7,5,1] := by
    simpa [Terminal56SixSixteenSixthSource.source53,ej0,origin.2.1,origin.2.2] using source.q53
  obtain ⟨n53,n53val,q53wide⟩ := actual_extend width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 7 hw8 _ q53seven
  have n53four : n53.val=4 := n53val.trans (old.nval.symm.trans n4)
  have q53 : (rows.getD (base+53) []).take 8=[12,10,5,6,7,5,1,4] := by
    simpa only [n53four] using q53wide
  have cut53eight : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=1 :=
    old.Pcut.symm.trans p1
  have cut54eight : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8=1 :=
    old.Qcut.symm.trans q1
  have cut55eight : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=0 :=
    old.Rcut.symm.trans r0
  obtain ⟨I53,I53cut,forward53eight⟩ := actual_forward width rows hc base hb
    53 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+54) []).take 8=
    (step 53 ((rows.getD (base+53) []).take 8) I53.val).take 8 at forward53eight
  have I53one : I53.val=1 := I53cut.trans cut53eight
  have q54 : (rows.getD (base+54) []).take 8=[5,1,11,12,14,10,2,9] := by
    rw [q53,I53one] at forward53eight
    exact forward53eight.trans row54_four
  obtain ⟨I54,I54cut,forward54eight⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) I54.val).take 8 at forward54eight
  have I54one : I54.val=1 := I54cut.trans cut54eight
  have q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,3,12] := by
    rw [q54,I54one] at forward54eight
    exact forward54eight.trans row55_four
  obtain ⟨I55,I55cut,forward55eight⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+56) []).take 8=
    (step 55 ((rows.getD (base+55) []).take 8) I55.val).take 8 at forward55eight
  have I55zero : I55.val=0 := I55cut.trans cut55eight
  have q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,7,4] := by
    rw [q55,I55zero] at forward55eight
    exact forward55eight.trans row56_four
  have cut57seven : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 := by
    rcases old.source57 with first | second | third
    · exact first.2.2
    · omega
    · omega
  have inlet54 : leftLow (base+54) (cut (base+54))=leftLow 54 (cut 54) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have inlet55 : leftLow (base+55) (cut (base+55))=leftLow 55 (cut 55) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low54eight : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 8=0 := by
    simpa only [lowCarryAt,q54,inlet54] using low54_zero
  have low55eight : lowCarryAt (rows.getD (base+55) [])
      (leftLow (base+55) (cut (base+55))) 8=1 := by
    simpa only [lowCarryAt,q55,inlet55] using low55_one
  have hw10 : 10≤width := by
    by_cases wide : 10≤width
    · exact wide
    · have narrow : width=9 := by omega
      rcases endcarry_cases base hb with end54 | end55
      · have edge := actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide))
        rcases edge_ports width (base+54) _ _ edge with
          ⟨len,_,_,_,_,_,lowExit,_,highExit⟩
        have index : 8<(rows.getD (base+54) []).length := by rw [len]; omega
        have lowRec := lowCarryAt_succ (rows.getD (base+54) [])
          (leftLow (base+54) (cut (base+54))) 8 index
        have highRec := highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 8 index
        rw [narrow] at lowExit highExit
        rw [lowExit,low54eight,end54] at lowRec
        rw [cut54eight,highExit,end54] at highRec
        omega
      · have edge := actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide))
        rcases edge_ports width (base+55) _ _ edge with
          ⟨len,_,_,_,_,_,lowExit,_,highExit⟩
        have index : 8<(rows.getD (base+55) []).length := by rw [len]; omega
        have lowRec := lowCarryAt_succ (rows.getD (base+55) [])
          (leftLow (base+55) (cut (base+55))) 8 index
        have highRec := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 8 index
        rw [narrow] at lowExit highExit
        rw [lowExit,low55eight,end55] at lowRec
        rw [cut55eight,highExit,end55] at highRec
        omega
  have entry53 : (rows.getD (base+53) []).take 5=[12,10,5,6,7] := by
    have cropped := congrArg (List.take 5) q53
    simpa only [List.take_take] using cropped
  have incoming52 := Terminal53FiveSixSevenIncoming.caps_phase53_five_six_seven_incoming_profile
    width rows hc base hb hw7 entry53
  obtain ⟨s52,t52,u52,v52,w52,x52,F52old,prior52⟩ := incoming52.prior
  have w52cases : w52.val=4 ∨ w52.val=13 := by
    simpa only [prior52.wval] using incoming52.sixth52
  have q52seven : (rows.getD (base+52) []).take 7=
      [13,s52.val,t52.val,u52.val,v52.val,w52.val,x52.val] := prior52.q52
  have q52five : (rows.getD (base+52) []).take 5=
      [13,s52.val,t52.val,u52.val,v52.val] := by
    have cropped := congrArg (List.take 5) q52seven
    simpa only [List.take_take] using cropped
  have inlet52 : leftLow (base+52) (cut (base+52))=leftLow 52 (cut 52) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide)))
  have low5bound : low5 s52.val t52.val u52.val v52.val≤1 := by
    have bounded := ports52.2.2.2.1 5
    simpa only [lowCarryAt,q52five,inlet52,low5] using bounded
  have sixth53five : (rows.getD (base+53) []).getD 5 0=5 :=
    take_value _ _ 8 5 (by decide) q53
  have seventh53one : (rows.getD (base+53) []).getD 6 0=1 :=
    take_value _ _ 8 6 (by decide) q53
  have eighth53four : (rows.getD (base+53) []).getD 7 0=4 :=
    take_value _ _ 8 7 (by decide) q53
  obtain ⟨F52,F52cut,forward52six⟩ := actual_forward52 width rows hc base hb
    52 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+53) []).take 6=
    (step 52 ((rows.getD (base+52) []).take 7) F52.val).take 6 at forward52six
  rw [q52seven] at forward52six
  have observed53six := take_value _ _ 6 5 (by decide) forward52six
  have image52six : reflected w52.val x52.val
      (low6 s52.val t52.val u52.val v52.val w52.val) F52.val=5 :=
    (observed53six.trans (coordinate52_sixth s52.val t52.val u52.val v52.val
      w52.val x52.val F52.val)).symm.trans sixth53five
  have x52cases : x52.val=1 ∨ x52.val=10 := seventh52_ports
    w52.val x52.val (low5 s52.val t52.val u52.val v52.val) F52.val
    w52cases (Nat.le_of_lt_succ x52.isLt) low5bound
    (Nat.le_of_lt_succ F52.isLt) image52six
  obtain ⟨y52,y52val,q52eight⟩ := actual_extend width rows hc (base+52)
    (phase_lt base 52 hb (by decide)) 7 hw8 _ q52seven
  change (rows.getD (base+52) []).take 8=
    [13,s52.val,t52.val,u52.val,v52.val,w52.val,x52.val,y52.val] at q52eight
  obtain ⟨G52,G52cut,forward52seven⟩ := actual_forward52 width rows hc base hb
    52 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+53) []).take 7=
    (step 52 ((rows.getD (base+52) []).take 8) G52.val).take 7 at forward52seven
  rw [q52eight] at forward52seven
  have observed53seven := take_value _ _ 7 6 (by decide) forward52seven
  have image52seven : reflected x52.val y52.val
      (low7 s52.val t52.val u52.val v52.val w52.val x52.val) G52.val=1 :=
    (observed53seven.trans (coordinate52_seventh s52.val t52.val u52.val v52.val
      w52.val x52.val y52.val G52.val)).symm.trans seventh53one
  have y52cases : y52.val=0 ∨ (x52.val=10 ∧ y52.val=9) := eighth52_ports
    w52.val x52.val y52.val (low5 s52.val t52.val u52.val v52.val) G52.val
    w52cases x52cases (Nat.le_of_lt_succ y52.isLt) low5bound
    (Nat.le_of_lt_succ G52.isLt) image52seven
  obtain ⟨z52,z52val,q52nine⟩ := actual_extend width rows hc (base+52)
    (phase_lt base 52 hb (by decide)) 8 hw9 _ q52eight
  change (rows.getD (base+52) []).take 9=
    [13,s52.val,t52.val,u52.val,v52.val,w52.val,x52.val,y52.val,z52.val] at q52nine
  obtain ⟨H52,H52cut,forward52eight⟩ := actual_forward52 width rows hc base hb
    52 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+53) []).take 8=
    (step 52 ((rows.getD (base+52) []).take 9) H52.val).take 8 at forward52eight
  rw [q52nine] at forward52eight
  have observed53eight := take_value _ _ 8 7 (by decide) forward52eight
  have image52eight : reflected y52.val z52.val
      (low8 s52.val t52.val u52.val v52.val w52.val x52.val y52.val) H52.val=4 :=
    (observed53eight.trans (coordinate52_eighth s52.val t52.val u52.val v52.val
      w52.val x52.val y52.val z52.val H52.val)).symm.trans eighth53four
  have z52cases : z52.val=4 ∨ z52.val=13 := ninth52_ports
    w52.val x52.val y52.val z52.val (low5 s52.val t52.val u52.val v52.val) H52.val
    w52cases x52cases y52cases (Nat.le_of_lt_succ z52.isLt) low5bound
    (Nat.le_of_lt_succ H52.isLt) image52eight
  obtain ⟨n52,n52val,q52ten⟩ := actual_extend width rows hc (base+52)
    (phase_lt base 52 hb (by decide)) 9 hw10 _ q52nine
  change (rows.getD (base+52) []).take 10=
    [13,s52.val,t52.val,u52.val,v52.val,w52.val,x52.val,y52.val,z52.val,n52.val] at q52ten
  obtain ⟨J52,J52cut,forward52nine⟩ := actual_forward52 width rows hc base hb
    52 (by decide) 10 (by decide) hw10 9 (by decide)
  change (rows.getD (base+53) []).take 9=
    (step 52 ((rows.getD (base+52) []).take 10) J52.val).take 9 at forward52nine
  rw [q52ten] at forward52nine
  have low9bound : low9 s52.val t52.val u52.val v52.val w52.val x52.val y52.val z52.val≤1 := by
    have bounded := ports52.2.2.2.1 9
    simpa only [lowCarryAt,q52nine,inlet52,low9,low8,low7,low6,low5] using bounded
  have observed53nine := take_value _ _ 9 8 (by decide) forward52nine
  have image53nine : (rows.getD (base+53) []).getD 8 0=
      reflected z52.val n52.val
        (low9 s52.val t52.val u52.val v52.val w52.val x52.val y52.val z52.val) J52.val :=
    observed53nine.trans (coordinate52_ninth s52.val t52.val u52.val v52.val
      w52.val x52.val y52.val z52.val n52.val J52.val)
  have upper53 : (rows.getD (base+53) []).getD 8 0≤14 := by
    rw [image53nine]
    exact ninth53_upper z52.val n52.val
      (low9 s52.val t52.val u52.val v52.val w52.val x52.val y52.val z52.val) J52.val
      z52cases (Nat.le_of_lt_succ n52.isLt) low9bound (Nat.le_of_lt_succ J52.isLt)
  obtain ⟨w53,w53val,q53nine⟩ := actual_extend width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 8 hw9 _ q53
  change (rows.getD (base+53) []).take 9=[12,10,5,6,7,5,1,4,w53.val] at q53nine
  obtain ⟨w54,w54val,q54nine⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 8 hw9 _ q54
  change (rows.getD (base+54) []).take 9=[5,1,11,12,14,10,2,9,w54.val] at q54nine
  obtain ⟨w55,w55val,q55nine⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 8 hw9 _ q55
  change (rows.getD (base+55) []).take 9=[7,6,3,5,8,6,3,12,w55.val] at q55nine
  obtain ⟨w56,w56val,q56nine⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 8 hw9 _ q56
  change (rows.getD (base+56) []).take 9=[14,12,6,10,16,12,7,4,w56.val] at q56nine
  obtain ⟨A53,A53cut,forward53nine⟩ := actual_forward width rows hc base hb
    53 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+54) []).take 9=
    (step 53 ((rows.getD (base+53) []).take 9) A53.val).take 9 at forward53nine
  rw [q53nine] at forward53nine
  have observed54nine := take_value _ _ 9 8 (by decide) forward53nine
  have image54ninth : w54.val=n54 w53.val A53.val :=
    w54val.trans (observed54nine.trans (coordinate53_ninth w53.val A53.val))
  obtain ⟨A54,A54cut,forward54nine⟩ := actual_forward width rows hc base hb
    54 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+55) []).take 9=
    (step 54 ((rows.getD (base+54) []).take 9) A54.val).take 9 at forward54nine
  rw [q54nine] at forward54nine
  have observed55nine := take_value _ _ 9 8 (by decide) forward54nine
  have image55ninth : w55.val=n55 w53.val A53.val A54.val := by
    have cell := w55val.trans (observed55nine.trans (coordinate54_ninth w54.val A54.val))
    simpa only [image54ninth,n55] using cell
  obtain ⟨A55,A55cut,forward55nine⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+56) []).take 9=
    (step 55 ((rows.getD (base+55) []).take 9) A55.val).take 9 at forward55nine
  rw [q55nine] at forward55nine
  have observed56nine := take_value _ _ 9 8 (by decide) forward55nine
  have image56ninth : w56.val=n56 w53.val A53.val A54.val A55.val := by
    have cell := w56val.trans (observed56nine.trans (coordinate55_ninth w55.val A55.val))
    simpa only [image55ninth,n56] using cell
  obtain ⟨A56,A56cut,forward56eight⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+57) []).take 8=
    (step 56 ((rows.getD (base+56) []).take 9) A56.val).take 8 at forward56eight
  rw [q56nine] at forward56eight
  have observed57eight := take_value _ _ 8 7 (by decide) forward56eight
  have image57eighth : (rows.getD (base+57) []).getD 7 0=
      n57 w53.val A53.val A54.val A55.val A56.val := by
    have cell := observed57eight.trans (coordinate56_eighth w56.val A56.val)
    simpa only [image56ninth,n57] using cell
  have upperW53 : w53.val≤14 := by simpa only [w53val] using upper53
  have rec53 := actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
    8 hw9 _ q53nine A53 A53cut
  have gate53nine : (w53.val+A53.val)/10=1 := rec53.symm.trans cut53eight
  have rec54 := actual_cut width rows hc (base+54) (phase_lt base 54 hb (by decide))
    8 hw9 _ q54nine A54 A54cut
  have gate54nine : (n54 w53.val A53.val+A54.val)/10=1 := by
    rw [←image54ninth]
    exact rec54.symm.trans cut54eight
  have rec55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    8 hw9 _ q55nine A55 A55cut
  have gate55nine : (n55 w53.val A53.val A54.val+A55.val)/10=0 := by
    rw [←image55ninth]
    exact rec55.symm.trans cut55eight
  have lower57 : 10≤(rows.getD (base+57) []).getD 7 0 := by
    rw [image57eighth]
    exact future_lower w53 A53 A54 A55 A56 upperW53 gate53nine gate54nine gate55nine
  exact {
    prior := ⟨n,m,l,s,r,P,Q,R,K,old⟩
    incoming52 := incoming52
    width_ten := hw10
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    ninth53_upper := upper53
    eighth57_lower := lower57
    cut57_seven := cut57seven }

theorem caps_phase56_six_sixteen_twelve_sixteen_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16)
    (h56eight : (rows.getD (base+56) []).getD 7 0=4) : False := by
  have p := caps_phase56_six_sixteen_twelve_sixteen_four_profile
    width rows hc base hb h56 h16 h12 h61 h56eight
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  have index57 : 7<(rows.getD (base+57) []).length := by
    rw [ports57.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<10) p.width_ten
  have rec57 := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 7 index57
  rw [p.cut57_seven] at rec57
  have lower := p.eighth57_lower
  omega

#print axioms caps_phase56_six_sixteen_twelve_sixteen_four_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_four_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosed

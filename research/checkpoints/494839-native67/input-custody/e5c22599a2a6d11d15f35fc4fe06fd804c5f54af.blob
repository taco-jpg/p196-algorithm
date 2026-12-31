import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncoming
open ColumnNormalization Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
open Terminal56SixSixteenTwelveSixteenFourClosed Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5
private abbrev getD_bound := p196TwelveHelper7

theorem caps_middle_eight_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry : (Q rows base 53).take 8=[12,10,5,6,7,5,8,4]) : False := by
  have entry5 : (Q rows base 53).take 5=[12,10,5,6,7] := by
    simpa only [List.take_take] using congrArg (List.take 5) entry
  have prior := Terminal53FiveSixSevenIncoming.caps_phase53_five_six_seven_incoming_profile
    width rows hc base hb (by omega) entry5
  have ports := edge_ports width (base+52) _ _
    (actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide)))
  have idx5 : 5<(Q rows base 52).length := by rw [ports.1]; omega
  have idx6 : 6<(Q rows base 52).length := by rw [ports.1]; omega
  have low6 : L rows base 52 6=
      ((Q rows base 52).getD 5 0+L rows base 52 5)/10 :=
    lowCarryAt_succ _ _ 5 idx5
  have low7 : L rows base 52 7=
      ((Q rows base 52).getD 6 0+L rows base 52 6)/10 :=
    lowCarryAt_succ _ _ 6 idx6
  have val5 : (Q rows base 53).getD 5 0=5 :=
    take_value _ _ 8 5 (by decide) entry
  have val6 : (Q rows base 53).getD 6 0=8 :=
    take_value _ _ 8 6 (by decide) entry
  have val7 : (Q rows base 53).getD 7 0=4 :=
    take_value _ _ 8 7 (by decide) entry
  have image6 := caps_moving52_reflected width rows hc base hb 5 (by omega)
  rw [val5,low6] at image6
  have scalar6 : reflected ((Q rows base 52).getD 5 0)
      ((Q rows base 52).getD 6 0)
      (((Q rows base 52).getD 5 0+L rows base 52 5)/10)
      (H rows base 52 7)=5 := image6.symm
  have xports := seventh52_ports
    ((Q rows base 52).getD 5 0) ((Q rows base 52).getD 6 0)
    (L rows base 52 5) (H rows base 52 7) prior.sixth52
    (getD_bound _ 6 ports.2.2.1) (ports.2.2.2.1 5)
    (ports.2.2.2.2.1 7) scalar6
  have image7 := caps_moving52_reflected width rows hc base hb 6 (by omega)
  rw [val6,low7,low6] at image7
  have scalar7 : reflected ((Q rows base 52).getD 6 0)
      ((Q rows base 52).getD 7 0)
      (((Q rows base 52).getD 6 0+
        ((Q rows base 52).getD 5 0+L rows base 52 5)/10)/10)
      (H rows base 52 8)=8 := image7.symm
  have yports := middle_eighth52
    ((Q rows base 52).getD 5 0) ((Q rows base 52).getD 6 0)
    ((Q rows base 52).getD 7 0) (L rows base 52 5) (H rows base 52 8)
    prior.sixth52 xports (getD_bound _ 7 ports.2.2.1)
    (ports.2.2.2.1 5) (ports.2.2.2.2.1 8) scalar7
  have image8 := caps_moving52_reflected width rows hc base hb 7 (by omega)
  change (Q rows base 53).getD 7 0=
    reflected ((Q rows base 52).getD 7 0) ((Q rows base 52).getD 8 0)
      (L rows base 52 8) (H rows base 52 9) at image8
  have lower := middle_eighth53_lower
    ((Q rows base 52).getD 7 0) ((Q rows base 52).getD 8 0)
    (L rows base 52 8) (H rows base 52 9) yports
    (getD_bound _ 8 ports.2.2.1) (ports.2.2.2.2.1 9)
  rw [←image8,val7] at lower
  omega

structure OuterProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  sixth52 : (Q rows base 52).getD 5 0=9
  seventh52 : (Q rows base 52).getD 6 0=5
  eighth52 : (Q rows base 52).getD 7 0=2 ∨ (Q rows base 52).getD 7 0=11
  ninth52 : (Q rows base 52).getD 8 0=7 ∨ (Q rows base 52).getD 8 0=16
  cut52_six : H rows base 52 6=0
  eighth53 : (Q rows base 53).getD 7 0=9

theorem caps_outer_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry : (Q rows base 53).take 5=[12,10,5,6,2] ∨
      (Q rows base 53).take 5=[12,14,10,11,6])
    (sixth : (Q rows base 53).getD 5 0=15)
    (seventh : (Q rows base 53).getD 6 0=7)
    (eighth : (Q rows base 53).getD 7 0=9 ∨ (Q rows base 53).getD 7 0=14) :
    OuterProfile rows base := by
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
      width rows hc base hb (by omega)
  have small : (Q rows base 53).take 5=
      (Terminal53IncomingBounds.row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) p.q53
  have input :
      (Terminal53IncomingBounds.row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=[12,10,5,6,2] ∨
      (Terminal53IncomingBounds.row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=[12,14,10,11,6] :=
    entry.elim (fun h => Or.inl (small.symm.trans h)) (fun h => Or.inr (small.symm.trans h))
  have value := take_value _ _ 6 5 (by decide) p.q53
  have six :
      (Terminal53IncomingBounds.row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=15 :=
    value.symm.trans sixth
  have out := outer_source52 s.val t.val u.val v.val w.val z.val f.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) input six
  have w9 : (Q rows base 52).getD 5 0=9 := p.wval.symm.trans out.1
  have z5 : (Q rows base 52).getD 6 0=5 := p.zval.symm.trans out.2.1
  have cut6 : H rows base 52 6=0 := p.cut6.trans out.2.2.2.1
  have ports := edge_ports width (base+52) _ _
    (actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide)))
  have idx6 : 6<(Q rows base 52).length := by rw [ports.1]; omega
  have idx7 : 7<(Q rows base 52).length := by rw [ports.1]; omega
  have low7 : L rows base 52 7=0 := by
    have rec := lowCarryAt_succ (Q rows base 52) (leftLow (base+52) (cut (base+52))) 6 idx6
    change L rows base 52 7=((Q rows base 52).getD 6 0+L rows base 52 6)/10 at rec
    rw [z5] at rec
    have bound : L rows base 52 6 ≤ 1 := ports.2.2.2.1 6
    omega
  have low8 : L rows base 52 8=((Q rows base 52).getD 7 0)/10 := by
    have rec := lowCarryAt_succ (Q rows base 52) (leftLow (base+52) (cut (base+52))) 7 idx7
    change L rows base 52 8=((Q rows base 52).getD 7 0+L rows base 52 7)/10 at rec
    simpa only [low7,Nat.add_zero] using rec
  have image7 := caps_moving52_reflected width rows hc base hb 6 (by omega)
  rw [seventh,z5,low7] at image7
  have scalar7 : reflected 5 ((Q rows base 52).getD 7 0) 0 (H rows base 52 8)=7 := image7.symm
  have yports := eighth52_two_eleven ((Q rows base 52).getD 7 0)
    (H rows base 52 8) (getD_bound _ 7 ports.2.2.1)
    (ports.2.2.2.2.1 8) scalar7
  have image8 := caps_moving52_reflected width rows hc base hb 7 (by omega)
  change (Q rows base 53).getD 7 0=
    reflected ((Q rows base 52).getD 7 0) ((Q rows base 52).getD 8 0)
      (L rows base 52 8) (H rows base 52 9) at image8
  have upper := eighth53_upper ((Q rows base 52).getD 7 0) ((Q rows base 52).getD 8 0)
    (L rows base 52 8) (H rows base 52 9) yports
    (getD_bound _ 8 ports.2.2.1) (ports.2.2.2.2.1 9)
  rw [←image8] at upper
  have e9 : (Q rows base 53).getD 7 0=9 := by omega
  rw [e9,low8] at image8
  have zports := ninth52_seven_sixteen
    ((Q rows base 52).getD 7 0) ((Q rows base 52).getD 8 0)
    (H rows base 52 9) yports (getD_bound _ 8 ports.2.2.1)
    (ports.2.2.2.2.1 9) image8.symm
  exact {
    prior := ⟨s,t,u,v,w,z,f,p⟩
    sixth52 := w9
    seventh52 := z5
    eighth52 := yports
    ninth52 := zports
    cut52_six := cut6
    eighth53 := e9 }

private theorem jvalues (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have hj := j.isLt
  have values : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases values with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem source54_seventh (j : Fin 3) (t m : Nat) :
    (Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m]).getD 6 0=t := by
  rcases jvalues j with rfl | rfl | rfl <;> rfl

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ n m l s r : Fin 19, ∃ P Q R K : Fin 2,
    Terminal56SixSixteenTwelveSixteenBackward.ActualProfile
      width rows base n m l s r P Q R K
  incoming : OuterProfile rows base
  source53 : (Q rows base 53).take 8=[12,10,5,6,2,15,7,9] ∨
    (Q rows base 53).take 8=[12,14,10,11,6,15,7,9]
  cut53_eight : H rows base 53 8=1
  cut54_eight : H rows base 54 8=0
  cut55_eight : H rows base 55 8=1

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (h12 : (Q rows base 56).getD 5 0=12)
    (h61 : (Q rows base 61).getD 4 0=16)
    (h56eight : (Q rows base 56).getD 7 0=13) :
    ActualProfile width rows base := by
  obtain ⟨n,m,l,s,r,P,Qc,R,K,old⟩ :=
    Terminal56SixSixteenTwelveSixteenBackward.caps_phase56_six_sixteen_twelve_sixteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  have hw9 : 9≤width := old.width_nine
  have r13 : r.val=13 := old.rval.trans h56eight
  obtain ⟨jd,yd,td,zd,ad,table,zval,data54,gate53,image54,image55,image56,gate55⟩ :=
    old.backward_data
  have raw := thirteen_incoming yd ad.val td zd n P Qc R table
    gate53 gate55 (image56.symm.trans r13)
  have td16 : td=16 := by rcases raw with first | second <;> omega
  have p1 : P.val=1 := by rcases raw with first | second <;> omega
  have q0 : Qc.val=0 := by rcases raw with first | second <;> omega
  have r1 : R.val=1 := by rcases raw with first | second <;> omega
  have nvalues : n.val=4 ∨ n.val=9 ∨ n.val=14 := by
    rcases raw with first | second <;> omega
  have observed54 := take_value _ _ 8 6 (by decide) data54
  have actualT : (Q rows base 54).getD 6 0=16 :=
    observed54.trans ((source54_seventh jd td m.val).trans td16)
  obtain ⟨j,x,a,b,c,A,C,y,t,z,history⟩ := old.origins.prior
  have source := history.prior
  have t16 : t=16 := source.tval.trans actualT
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have index7 : 7<(Q rows base 53).length := by rw [ports53.1]; omega
  have rec53 := highCarryAt_eq (Q rows base 53) (scalarCarry (base+53)) 7 index7
  rw [←old.nval,←old.Pcut] at rec53
  have actualGate : (n.val+P.val)/10=A.val := rec53.symm.trans source.Acut.symm
  have expanded := take_succ_getD (Q rows base 53) 7 index7
  rw [source.q53,←old.nval] at expanded
  have wide53 : (Q rows base 53).take 8=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y,n.val] := by
    simpa only [List.append_assoc] using expanded
  rcases history.selected with middle | outer
  · have members := middle.2.2
    rw [t16] at members
    simp only [Terminal56SixSixteenTwelveThreeSevenths.MiddleImage,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at members
    have y8 : y=8 := by omega
    have a0 : A.val=0 := by omega
    have n4 : n.val=4 := by omega
    have j1 : j=(1 : Fin 3) := Fin.ext middle.1
    rw [j1,middle.2.1,y8,n4] at wide53
    change (Q rows base 53).take 8=[12,10,5,6,7,5,8,4] at wide53
    exact False.elim (caps_middle_eight_four_excluded width rows hc base hb hw9 wide53)
  · have members := outer.2.2
    rw [t16] at members
    simp only [Terminal56SixSixteenTwelveThreeSevenths.OuterImage,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at members
    have y7 : y=7 := by omega
    have a1 : A.val=1 := by omega
    have nouter : n.val=9 ∨ n.val=14 := by omega
    have sources :
        (Q rows base 53).take 8=[12,10,5,6,2,15,7,n.val] ∨
        (Q rows base 53).take 8=[12,14,10,11,6,15,7,n.val] := by
      rcases outer.1 with jzero | jtwo
      · have ej : j=(0 : Fin 3) := Fin.ext jzero
        rw [ej,outer.2.1,y7] at wide53
        exact Or.inl wide53
      · have ej : j=(2 : Fin 3) := Fin.ext jtwo
        rw [ej,outer.2.1,y7] at wide53
        exact Or.inr wide53
    have entry :
        (Q rows base 53).take 5=[12,10,5,6,2] ∨
        (Q rows base 53).take 5=[12,14,10,11,6] := by
      rcases sources with first | second
      · exact Or.inl (by simpa only [List.take_take] using congrArg (List.take 5) first)
      · exact Or.inr (by simpa only [List.take_take] using congrArg (List.take 5) second)
    have sixth : (Q rows base 53).getD 5 0=15 := by
      rcases sources with first | second
      · exact take_value _ _ 8 5 (by decide) first
      · exact take_value _ _ 8 5 (by decide) second
    have seventh : (Q rows base 53).getD 6 0=7 := by
      rcases sources with first | second
      · exact take_value _ _ 8 6 (by decide) first
      · exact take_value _ _ 8 6 (by decide) second
    have eighth : (Q rows base 53).getD 7 0=9 ∨ (Q rows base 53).getD 7 0=14 := by
      simpa only [old.nval] using nouter
    have incoming := caps_outer_profile width rows hc base hb hw9 entry sixth seventh eighth
    have n9 : n.val=9 := old.nval.trans incoming.eighth53
    have source53 :
        (Q rows base 53).take 8=[12,10,5,6,2,15,7,9] ∨
        (Q rows base 53).take 8=[12,14,10,11,6,15,7,9] := by
      simpa only [n9] using sources
    exact {
      prior := ⟨n,m,l,s,r,P,Qc,R,K,old⟩
      incoming := incoming
      source53 := source53
      cut53_eight := old.Pcut.symm.trans p1
      cut54_eight := old.Qcut.symm.trans q0
      cut55_eight := old.Rcut.symm.trans r1 }

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_forced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (h12 : (Q rows base 56).getD 5 0=12)
    (h61 : (Q rows base 61).getD 4 0=16) :
    (Q rows base 56).getD 7 0=13 := by
  have selected :=
    Terminal56SixSixteenTwelveSixteenBackward.caps_phase56_six_sixteen_twelve_sixteen_backward_ports
      width rows hc base hb h56 h16 h12 h61
  rcases selected with four | thirteen | seventeen
  · exact False.elim
      (Terminal56SixSixteenTwelveSixteenFourClosed.caps_phase56_six_sixteen_twelve_sixteen_four_excluded
        width rows hc base hb h56 h16 h12 h61 four.2.2.2)
  · exact thirteen.2.2.2
  · exact False.elim
      (Terminal56SixSixteenTwelveSixteenSeventeenClosed.caps_phase56_six_sixteen_twelve_sixteen_seventeen_excluded
        width rows hc base hb h56 h16 h12 h61 seventeen.2.2.2)

theorem caps_phase56_six_sixteen_twelve_sixteen_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (h12 : (Q rows base 56).getD 5 0=12)
    (h61 : (Q rows base 61).getD 4 0=16) :
    ActualProfile width rows base :=
  caps_phase56_six_sixteen_twelve_sixteen_thirteen_incoming_profile
    width rows hc base hb h56 h16 h12 h61
    (caps_phase56_six_sixteen_twelve_sixteen_thirteen_forced width rows hc base hb h56 h16 h12 h61)

#print axioms caps_middle_eight_four_excluded
#print axioms caps_outer_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_incoming_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_forced
#print axioms caps_phase56_six_sixteen_twelve_sixteen_source_profile
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncoming

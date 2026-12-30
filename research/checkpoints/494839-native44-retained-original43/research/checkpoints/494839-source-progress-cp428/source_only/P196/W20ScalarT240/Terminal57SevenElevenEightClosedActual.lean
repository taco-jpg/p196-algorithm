import Lean
import P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
import P196.W20ScalarT240.Terminal57SevenSourceActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal57SevenElevenEightClosed
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenElevenEightEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196SevenElevenEightEdge
elab "p196SevenElevenEightValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenElevenEightValue
elab "p196SevenElevenEightExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenElevenEightExtend
elab "p196SevenElevenEightForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196SevenElevenEightForward

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤56) :
    edgeB width (base+s) (Q rows base s) (Q rows base (s+1))=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem extend_four (q prefix : List Nat) (hw : 5≤q.length)
    (entry : q.take 4=prefix) :
    q.take 5=prefix ++ [q.getD 4 0] := by
  calc
    _ = q.take 4 ++ [q.getD 4 0] := take_succ_getD q 4 (by omega)
    _ = prefix ++ [q.getD 4 0] := congrArg (fun s => s ++ [q.getD 4 0]) entry

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2) : Prop where
  prior : Terminal53TwelveIncoming.ActualProfile rows base s t u v d
  entry53 : (Q rows base 53).take 4=[12,14,12,11]
  source_fourth52 : u.val=6 ∨ u.val=15
  source_fifth52 : v.val=5 ∨ v.val=14
  width_five : 5≤width
  boundary : width=5 → base=160 ∧ (Q rows base 53).getD 4 0=10
  interior : 6≤width →
    H rows base 52 5=((Q rows base 52).getD 5 0+H rows base 52 6)/10 ∧
    (Q rows base 53).getD 4 0=
      ((Q rows base 52).getD 5 0+L rows base 52 5)%10+(v.val+d.val)%10
  fifth53_upper : (Q rows base 53).getD 4 0≤15

theorem caps_phase53_twelve_eleven_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 4=[12,14,12,11]) :
    ∃ s t u v : Fin 19, ∃ d : Fin 2, IncomingProfile width rows base s t u v d := by
  have entry3 : (Q rows base 53).take 3=[12,14,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨s,t,u,v,d,prior⟩ :=
    Terminal53TwelveIncoming.caps_phase53_twelve_incoming_profile
      width rows hc base hb entry3
  have model : Terminal53IncomingBounds.row53 s.val t.val u.val v.val d.val=
      [12,14,12,11] := prior.prior.q53.symm.trans entry
  have source := incoming_eleven_ports s.val t.val u.val v.val d.val
    prior.prior.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) model
  have values : (Q rows base 52).getD 4 0=5 ∨
      (Q rows base 52).getD 4 0=14 := by
    simpa only [prior.prior.vval] using source.2
  have hw5 := caps_width_five width rows hc
  have boundary : width=5 → base=160 ∧ (Q rows base 53).getD 4 0=10 := by
    intro hw
    have tail52 := caps_scalar_tail width rows hc (base+52) (by omega)
    have tail53 := caps_scalar_tail width rows hc (base+53) (by omega)
    change (Q rows base 52).getD (width-1) 0=scalar (base+52) at tail52
    change (Q rows base 53).getD (width-1) 0=scalar (base+53) at tail53
    rw [hw] at tail52 tail53
    rcases hb with rfl | rfl | rfl
    · change (Q rows 0 52).getD 4 0=2 at tail52
      omega
    · change (Q rows 80 52).getD 4 0=8 at tail52
      omega
    · change (Q rows 160 53).getD 4 0=10 at tail53
      exact ⟨rfl,tail53⟩
  have interior : 6≤width →
      H rows base 52 5=((Q rows base 52).getD 5 0+H rows base 52 6)/10 ∧
      (Q rows base 53).getD 4 0=
        ((Q rows base 52).getD 5 0+L rows base 52 5)%10+(v.val+d.val)%10 := by
    intro hw6
    have ports := edge_ports width (base+52) _ _
      (actual_edge width rows hc (base+52) (by omega))
    have hi : 5<(Q rows base 52).length := by rw [ports.1]; omega
    have linked := highCarryAt_eq (Q rows base 52) (scalarCarry (base+52)) 5 hi
    change H rows base 52 5=
      ((Q rows base 52).getD 5 0+H rows base 52 6)/10 at linked
    have image := caps_moving52_reflected width rows hc base hb 4 (by omega)
    change (Q rows base 53).getD 4 0=
      ((Q rows base 52).getD 5 0+L rows base 52 5)%10+
        ((Q rows base 52).getD 4 0+
          ((Q rows base 52).getD 5 0+H rows base 52 6)/10)%10 at image
    have same_d : d.val=H rows base 52 5 := prior.prior.dcut
    have same_v : v.val=(Q rows base 52).getD 4 0 := prior.prior.vval
    rw [←linked,←same_d,←same_v] at image
    exact ⟨linked,image⟩
  have upper : (Q rows base 53).getD 4 0≤15 := by
    by_cases hw : width=5
    · have last := (boundary hw).2
      omega
    · have hw6 : 6≤width := by omega
      rw [(interior hw6).2]
      exact reflected_fifth_upper v.val _ _ d.val source.2 (Nat.le_of_lt_succ d.isLt)
  exact ⟨s,t,u,v,d,{
    prior := prior
    entry53 := entry
    source_fourth52 := source.1
    source_fifth52 := source.2
    width_five := hw5
    boundary := boundary
    interior := interior
    fifth53_upper := upper }⟩

theorem caps_phase53_twelve_eleven_fifth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 4=[12,14,12,11]) :
    (Q rows base 53).getD 4 0≤15 := by
  obtain ⟨s,t,u,v,d,p⟩ :=
    caps_phase53_twelve_eleven_fifth_profile width rows hc base hb entry
  exact p.fifth53_upper

structure NextProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  prior : Terminal57SevenSource.ActualProfile rows base
  incoming52 : ∃ s t u v : Fin 19, ∃ e : Fin 2,
    IncomingProfile width rows base s t u v e
  width_five : 5≤width
  acut : a.val=H rows base 53 5
  bcut : b.val=H rows base 54 5
  ccut : c.val=H rows base 55 5
  dcut : d.val=H rows base 56 5
  q53 : (Q rows base 53).take 5=[12,14,12,11,(Q rows base 53).getD 4 0]
  q54 : (Q rows base 54).take 5=[5,10,6,4,(Q rows base 54).getD 4 0]
  q55 : (Q rows base 55).take 5=[7,6,7,10,(Q rows base 55).getD 4 0]
  q56 : (Q rows base 56).take 5=[14,12,15,1,(Q rows base 56).getD 4 0]
  image53 : (Q rows base 54).take 5=
    (step 53 [12,14,12,11,(Q rows base 53).getD 4 0] a.val).take 5
  image54 : (Q rows base 55).take 5=
    (step 54 [5,10,6,4,(Q rows base 54).getD 4 0] b.val).take 5
  image55 : (Q rows base 56).take 5=
    (step 55 [7,6,7,10,(Q rows base 55).getD 4 0] c.val).take 5
  image56 : (Q rows base 57).take 4=
    (step 56 [14,12,15,1,(Q rows base 56).getD 4 0] d.val).take 4
  fifth54 : (Q rows base 54).getD 4 0=next54 ((Q rows base 53).getD 4 0) a.val
  fifth55 : (Q rows base 55).getD 4 0=next55 ((Q rows base 54).getD 4 0) b.val
  fifth56 : (Q rows base 56).getD 4 0=next56 ((Q rows base 55).getD 4 0) c.val
  fourth57 : (Q rows base 57).getD 3 0=next57 ((Q rows base 56).getD 4 0) d.val
  linked53 : ((Q rows base 53).getD 4 0+a.val)/10=1
  linked54 : H rows base 54 4=((Q rows base 54).getD 4 0+b.val)/10
  linked55 : ((Q rows base 55).getD 4 0+c.val)/10=1
  linked56 : H rows base 56 4=((Q rows base 56).getD 4 0+d.val)/10
  fifth53_upper : (Q rows base 53).getD 4 0≤15

theorem caps_phase57_seven_eleven_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    ∃ a b c d : Fin 2, NextProfile width rows base a b c d := by
  have prior := Terminal57SevenSource.caps_phase57_seven_source_profile
    width rows hc base hb entry57
  obtain ⟨s,t,u,v,e,inc⟩ :=
    caps_phase53_twelve_eleven_fifth_profile width rows hc base hb prior.q53
  have hw := inc.width_five
  obtain ⟨x,A,B,C,D,old⟩ := prior.twelve
  have x11 : x.val=11 :=
    old.outgoing.xval.trans (take_value _ _ 4 3 (by decide) prior.q53)
  have A1 : A.val=1 := old.outgoing.acut.trans prior.cut53_four
  have C1 : C.val=1 := old.outgoing.ccut.trans prior.cut55_four
  have Bbit : B.val=0 ∨ B.val=1 := by omega
  have q54four : (Q rows base 54).take 4=[5,10,6,4] := by
    simpa only [Terminal53TwelveFourth.row54,x11,A1] using old.outgoing.q54
  have q55four : (Q rows base 55).take 4=[7,6,7,10] := by
    rcases Bbit with B0 | B1
    · simpa only [Terminal53TwelveFourth.row55,Terminal53TwelveFourth.row54,
        x11,A1,B0] using old.outgoing.q55
    · simpa only [Terminal53TwelveFourth.row55,Terminal53TwelveFourth.row54,
        x11,A1,B1] using old.outgoing.q55
  have q56four : (Q rows base 56).take 4=[14,12,15,1] := by
    rcases Bbit with B0 | B1
    · simpa only [Terminal53TwelveFourth.row56,Terminal53TwelveFourth.row55,
        Terminal53TwelveFourth.row54,x11,A1,B0,C1] using old.outgoing.q56
    · simpa only [Terminal53TwelveFourth.row56,Terminal53TwelveFourth.row55,
        Terminal53TwelveFourth.row54,x11,A1,B1,C1] using old.outgoing.q56
  have ports53 := edge_ports width (base+53) _ _ (phase_edge width rows hc base hb 53 (by decide))
  have ports54 := edge_ports width (base+54) _ _ (phase_edge width rows hc base hb 54 (by decide))
  have ports55 := edge_ports width (base+55) _ _ (phase_edge width rows hc base hb 55 (by decide))
  have ports56 := edge_ports width (base+56) _ _ (phase_edge width rows hc base hb 56 (by decide))
  have q53 : (Q rows base 53).take 5=[12,14,12,11,(Q rows base 53).getD 4 0] :=
    extend_four _ _ (by rw [ports53.1]; exact hw) prior.q53
  have q54 : (Q rows base 54).take 5=[5,10,6,4,(Q rows base 54).getD 4 0] :=
    extend_four _ _ (by rw [ports54.1]; exact hw) q54four
  have q55 : (Q rows base 55).take 5=[7,6,7,10,(Q rows base 55).getD 4 0] :=
    extend_four _ _ (by rw [ports55.1]; exact hw) q55four
  have q56 : (Q rows base 56).take 5=[14,12,15,1,(Q rows base 56).getD 4 0] :=
    extend_four _ _ (by rw [ports56.1]; exact hw) q56four
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw 4 (by decide)
  have image53 : (Q rows base 54).take 5=
      (step 53 [12,14,12,11,(Q rows base 53).getD 4 0] a.val).take 5 := by
    simpa only [q53] using out53
  have image54 : (Q rows base 55).take 5=
      (step 54 [5,10,6,4,(Q rows base 54).getD 4 0] b.val).take 5 := by
    simpa only [q54] using out54
  have image55 : (Q rows base 56).take 5=
      (step 55 [7,6,7,10,(Q rows base 55).getD 4 0] c.val).take 5 := by
    simpa only [q55] using out55
  have image56 : (Q rows base 57).take 4=
      (step 56 [14,12,15,1,(Q rows base 56).getD 4 0] d.val).take 4 := by
    simpa only [q56] using out56
  have f54 : (Q rows base 54).getD 4 0=next54 ((Q rows base 53).getD 4 0) a.val :=
    (take_value _ _ 5 4 (by decide) image53).trans (fifth54_image _ _)
  have f55 : (Q rows base 55).getD 4 0=next55 ((Q rows base 54).getD 4 0) b.val :=
    (take_value _ _ 5 4 (by decide) image54).trans (fifth55_image _ _)
  have f56 : (Q rows base 56).getD 4 0=next56 ((Q rows base 55).getD 4 0) c.val :=
    (take_value _ _ 5 4 (by decide) image55).trans (fifth56_image _ _)
  have f57 : (Q rows base 57).getD 3 0=next57 ((Q rows base 56).getD 4 0) d.val :=
    (take_value _ _ 4 3 (by decide) image56).trans (fourth57_image _ _)
  have link53 := highCarryAt_eq (Q rows base 53) (scalarCarry (base+53)) 4
    (by rw [ports53.1]; omega)
  have link54 := highCarryAt_eq (Q rows base 54) (scalarCarry (base+54)) 4
    (by rw [ports54.1]; omega)
  have link55 := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55)) 4
    (by rw [ports55.1]; omega)
  have link56 := highCarryAt_eq (Q rows base 56) (scalarCarry (base+56)) 4
    (by rw [ports56.1]; omega)
  rw [←acut] at link53
  rw [←bcut] at link54
  rw [←ccut] at link55
  rw [←dcut] at link56
  exact ⟨a,b,c,d,{
    prior := prior
    incoming52 := ⟨s,t,u,v,e,inc⟩
    width_five := hw
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    image53 := image53
    image54 := image54
    image55 := image55
    image56 := image56
    fifth54 := f54
    fifth55 := f55
    fifth56 := f56
    fourth57 := f57
    linked53 := link53.symm.trans prior.cut53_four
    linked54 := link54
    linked55 := link55.symm.trans prior.cut55_four
    linked56 := link56
    fifth53_upper := inc.fifth53_upper }⟩

/-- Direct actual shifted54 low-dead attachment. All three cut5 ports are
independent hypotheses on the same rows and base. -/
theorem shifted54_four_nine_low_dead
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q53 : (Q rows base 53).take 5=[12,14,12,11,14])
    (q54 : (Q rows base 54).take 5=[5,10,6,4,9])
    (high53 : H rows base 53 5=0) (high54 : H rows base 54 5=0)
    (high55 : H rows base 55 5=0) : False := by
  have hw := caps_width_five width rows hc
  have e53 := phase_edge width rows hc base hb 53 (by decide)
  have e54 := phase_edge width rows hc base hb 54 (by decide)
  have ports53 := edge_ports width (base+53) _ _ e53
  have ports54 := edge_ports width (base+54) _ _ e54
  have a3 : 3<(Q rows base 53).length := by rw [ports53.1]; omega
  have a4 : 4<(Q rows base 53).length := by rw [ports53.1]; omega
  have b2 : 2<(Q rows base 54).length := by rw [ports54.1]; omega
  have b3 : 3<(Q rows base 54).length := by rw [ports54.1]; omega
  have b4 : 4<(Q rows base 54).length := by rw [ports54.1]; omega
  have va3 : (Q rows base 53).getD 3 0=11 := take_value _ _ 5 3 (by decide) q53
  have va4 : (Q rows base 53).getD 4 0=14 := take_value _ _ 5 4 (by decide) q53
  have vb2 : (Q rows base 54).getD 2 0=6 := take_value _ _ 5 2 (by decide) q54
  have vb3 : (Q rows base 54).getD 3 0=4 := take_value _ _ 5 3 (by decide) q54
  have vb4 : (Q rows base 54).getD 4 0=9 := take_value _ _ 5 4 (by decide) q54
  have lowA3 := ports53.2.2.2.1 3
  have lowA4 : L rows base 53 4=1 := by
    have recurrence := lowCarryAt_succ (Q rows base 53)
      (leftLow (base+53) (cut (base+53))) 3 a3
    rw [va3] at recurrence
    omega
  have lowA5 : L rows base 53 5=1 := by
    have recurrence := lowCarryAt_succ (Q rows base 53)
      (leftLow (base+53) (cut (base+53))) 4 a4
    rw [va4,lowA4] at recurrence
    exact recurrence
  have lowB2 := ports54.2.2.2.1 2
  have lowB3 : L rows base 54 3=0 := by
    have recurrence := lowCarryAt_succ (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 2 b2
    rw [vb2] at recurrence
    omega
  have lowB4 : L rows base 54 4=0 := by
    have recurrence := lowCarryAt_succ (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 3 b3
    rw [vb3,lowB3] at recurrence
    exact recurrence
  have lowB5 : L rows base 54 5=0 := by
    have recurrence := lowCarryAt_succ (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 4 b4
    rw [vb4,lowB4] at recurrence
    exact recurrence
  have previous : highDigitAt (Q rows base 54) (scalarCarry (base+54)) 4=9 := by
    rw [highDigitAt_eq _ _ 4 b4,vb4,high54]
  have before : base+54-1=base+53 := by omega
  have next : (base+54+1)%240=base+55 := by omega
  have edgeA : edgeB width (base+54-1) (Q rows base 53) (Q rows base 54)=true := by
    simpa only [before] using e53
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+54)
    (Q rows base 53) (Q rows base 54) (Q rows base 55) edgeA e54
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw
    (by simpa only [before] using lowA5)
    (by simpa only [before] using high53)
    lowB5 high54 (by simpa only [next] using high55) previous

theorem profile_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d : Fin 2) (p : NextProfile width rows base a b c d)
    (eight : (Q rows base 57).getD 3 0=8) : False := by
  have middle := p.linked55
  rw [p.fifth55,p.fifth54] at middle
  have last := p.fourth57.symm.trans eight
  rw [p.fifth56,p.fifth55,p.fifth54] at last
  have ports := eight_ports ((Q rows base 53).getD 4 0) a.val b.val c.val d.val
    p.fifth53_upper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) p.linked53 middle last
  rcases ports with ⟨z14,a0,b0,c0,u9,_v13,_w7⟩
  have q53 : (Q rows base 53).take 5=[12,14,12,11,14] := by
    simpa only [z14] using p.q53
  have value54 : (Q rows base 54).getD 4 0=9 := p.fifth54.trans u9
  have q54 : (Q rows base 54).take 5=[5,10,6,4,9] := by
    simpa only [value54] using p.q54
  exact shifted54_four_nine_low_dead width rows hc base hb q53 q54
    (p.acut.symm.trans a0) (p.bcut.symm.trans b0) (p.ccut.symm.trans c0)

theorem caps_phase57_seven_fourth_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7])
    (eight : (Q rows base 57).getD 3 0=8) : False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase57_seven_eleven_next_profile width rows hc base hb entry57
  exact profile_eight_excluded width rows hc base hb a b c d p eight

/-- Coordinates: fourth57, cut57four, second61, third61, cut61three, cut65two. -/
def Selected (x a y z e t : Nat) : Prop :=
  (x,a,y,z,e,t)∈[(3,0,6,4,0,0),(4,0,6,8,1,0),(7,1,6,4,0,0)]

private theorem without_eight (x a y z e t : Nat)
    (old : Terminal57SevenSix.Selected x a y z e t) (neight : x≠8) :
    Selected x a y z e t := by
  simp only [Terminal57SevenSix.Selected,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at old
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases old with h | h | h | h <;> omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  next : ∃ a b c d : Fin 2, NextProfile width rows base a b c d
  selected : Selected ((Q rows base 57).getD 3 0)
    (H rows base 57 4) ((Q rows base 61).getD 1 0)
    ((Q rows base 61).getD 2 0) (H rows base 61 3) (H rows base 65 2)
  fourth57 : (Q rows base 57).getD 3 0∈[3,4,7]

theorem caps_phase57_seven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    ActualProfile width rows base := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase57_seven_eleven_next_profile width rows hc base hb entry57
  have neight : (Q rows base 57).getD 3 0≠8 :=
    fun eight => profile_eight_excluded width rows hc base hb a b c d p eight
  have selected := without_eight _ _ _ _ _ _ p.prior.future57.selected neight
  have values : (Q rows base 57).getD 3 0∈[3,4,7] := by
    have h := selected
    simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨⟨a,b,c,d,p⟩,selected,values⟩

theorem caps_phase57_seven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    (Q rows base 57).getD 3 0∈[3,4,7] :=
  (caps_phase57_seven_refined_profile width rows hc base hb entry57).fourth57

#print axioms caps_phase53_twelve_eleven_fifth_profile
#print axioms caps_phase53_twelve_eleven_fifth_upper
#print axioms caps_phase57_seven_eleven_next_profile
#print axioms shifted54_four_nine_low_dead
#print axioms profile_eight_excluded
#print axioms caps_phase57_seven_fourth_eight_excluded
#print axioms caps_phase57_seven_refined_profile
#print axioms caps_phase57_seven_fourth_values
end W20ScalarT240.Terminal57SevenElevenEightClosed

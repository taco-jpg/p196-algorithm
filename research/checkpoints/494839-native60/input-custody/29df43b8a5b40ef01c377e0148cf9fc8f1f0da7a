import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighthAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteenActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue
private abbrev take_succ_getD := p196TwoElevenFourThirteenTakeSucc
private abbrev take_getD := p196FiveFourteenTakeGetD
private abbrev actual_edge := p196FiveFourteenEdge

/-- The first inlet is old K2, the second is old K4; a/b are fresh cut8s. -/
def EighthPort (p n r h e c a b s : Nat) : Prop :=
  ((p=8 ∨ p=17) ∧ ((n=2 ∧ e=0) ∨ (n=11 ∧ e=1)) ∧
    r=10 ∧ a=0 ∧ h=0 ∧ c=0 ∧ s=9) ∨
  ((p=3 ∨ p=12) ∧ ((n=1 ∧ e=0) ∨ (n=10 ∧ e=1)) ∧
    r=4 ∧ a=1 ∧ h=9 ∧ b=c ∧ s=8+c)

/-- All50 old witnesses remain. M2/M3/M4 extend the same three source rows
to cut8, with the old K2/K3/K4 carried through their actual recurrences. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n r h : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightLateSeventh.ActualProfile width rows base z t p q s u v w x y z11
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11
  not_seven : p≠7
  not_sixteen : p≠16
  phase5_sixth : q=15
  width_nine : 9≤width
  old_port : FifteenPort z t p E2.val E3.val E4.val K3.val K4.val
    (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) (Terminal2ElevenNineLowEightSeventh.v4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val)
  nvalue : n=(Q rows base 2).getD 7 0
  rvalue : r=(Q rows base 3).getD 7 0
  hvalue : h=(Q rows base 4).getD 7 0
  n_bound : n≤18
  r_bound : r≤18
  h_bound : h≤18
  M2cut : M2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8
  M3cut : M3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8
  M4cut : M4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8
  link2 : K2.val=(n+M2.val)/10
  link3 : K3.val=(r+M3.val)/10
  link4 : K4.val=(h+M4.val)/10
  old5_zero : E5.val=0
  target_gate : (s+L5.val)/10=0
  q2 : (Q rows base 2).take 8=[3,9,11,9,1,t,p,n]
  q3 : (Q rows base 3).take 8=[9,13,1,1,z+10,Terminal2ElevenNineLowSixth.x3 z t E2.val,Terminal2ElevenNineLowEightSeventh.r3 t p E2.val,r]
  q4 : (Q rows base 4).take 8=
    [0,7,3,3,2*z+A3.val,Terminal2ElevenNineLowSixth.y4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val,Terminal2ElevenNineLowEightSeventh.v4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val,h]
  q5 : (Q rows base 5).take 7=[7,10,6,5,8,15,s]
  image2 : (Q rows base 3).take 8=
    (step 2 ((Q rows base 2).take 8) M2.val).take 8
  image3 : (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) M3.val).take 8
  image4 : (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) M4.val).take 7
  incoming_image : r=incoming3 t p n M2.val
  selected : EighthPort p n r h K2.val K4.val M3.val M4.val s
  phase5_seventh : s=8 ∨ s=9
  phase5_cut7_zero : L5.val=0

theorem profile_fifteen_eighth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t p q s u v w x y z11 : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 : Fin 2)
    (old : Terminal2ElevenNineLowEightLateSeventh.ActualProfile width rows base z t p q s u v w x y z11
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11)
    (not7 : p≠7) (not16 : p≠16) (fifteen : q=15) :
    ∃ n r h : Nat, ∃ M2 M3 M4 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n r h
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 := by
  have port := selected_fifteen z t p E2.val E3.val E4.val K2.val K3.val K4.val
    (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) (Terminal2ElevenNineLowEightSeventh.v4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val) q old.prior.selected fifteen not7 not16
  have zone : z=1 := port.1
  have hw8 : 8≤width := old.width_eight
  have source15 : Terminal5TenSixEightSixth.SourcePort q E5.val :=
    old.late.prior.selected.1
  have E5zero : E5.val=0 := by
    rcases source15 with ⟨ten,_⟩ | ⟨_,zero⟩
    · omega
    · exact zero
  have target : (s+L5.val)/10=0 := old.late.link5.symm.trans E5zero
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have ports3 := edge_ports width (base+3) _ _
    (actual_edge width rows hc (base+3) (by omega))
  have ports4 := edge_ports width (base+4) _ _
    (actual_edge width rows hc (base+4) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  have len3 : (Q rows base 3).length=width := ports3.1
  have len4 : (Q rows base 4).length=width := ports4.1
  let n := (Q rows base 2).getD 7 0
  let r := (Q rows base 3).getD 7 0
  let h := (Q rows base 4).getD 7 0
  have q2 : (Q rows base 2).take 8=[3,9,11,9,1,t,p,n] := by
    calc
      _ = (Q rows base 2).take 7++[n] :=
        take_succ_getD _ 7 (by rw [len2]; omega)
      _ = [3,9,11,9,1,t,p,n] := by rw [old.prior.source_seven,zone]; rfl
  have q3 : (Q rows base 3).take 8=
      [9,13,1,1,z+10,Terminal2ElevenNineLowSixth.x3 z t E2.val,Terminal2ElevenNineLowEightSeventh.r3 t p E2.val,r] := by
    calc
      _ = (Q rows base 3).take 7++[r] :=
        take_succ_getD _ 7 (by rw [len3]; omega)
      _ = [9,13,1,1,z+10,Terminal2ElevenNineLowSixth.x3 z t E2.val,Terminal2ElevenNineLowEightSeventh.r3 t p E2.val,r] := by rw [old.prior.q3]; rfl
  have q4 : (Q rows base 4).take 8=
      [0,7,3,3,2*z+A3.val,Terminal2ElevenNineLowSixth.y4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val,Terminal2ElevenNineLowEightSeventh.v4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val,h] := by
    calc
      _ = (Q rows base 4).take 7++[h] :=
        take_succ_getD _ 7 (by rw [len4]; omega)
      _ = [0,7,3,3,2*z+A3.val,Terminal2ElevenNineLowSixth.y4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val,Terminal2ElevenNineLowEightSeventh.v4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val,h] := by rw [old.prior.q4]; rfl
  have nb : n≤18 := ports2.2.2.1 n
    (List.mem_of_mem_take (by rw [q2]; simp))
  have rb : r≤18 := ports3.2.2.1 r
    (List.mem_of_mem_take (by rw [q3]; simp))
  have hbnd : h≤18 := ports4.2.2.1 h
    (List.mem_of_mem_take (by rw [q4]; simp))
  obtain ⟨M2,M2cut,out2⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 2 (by decide) 8 (by decide) hw8 8 (by decide)
  change M2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8 at M2cut
  change (Q rows base 3).take 8=
    (step 2 ((Q rows base 2).take 8) M2.val).take 8 at out2
  obtain ⟨M3,M3cut,out3⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 3 (by decide) 8 (by decide) hw8 8 (by decide)
  change M3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8 at M3cut
  change (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) M3.val).take 8 at out3
  obtain ⟨M4,M4cut,out4⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 4 (by decide) 8 (by decide) hw8 7 (by decide)
  change M4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8 at M4cut
  change (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) M4.val).take 7 at out4
  have M2b : M2.val≤1 := Nat.le_of_lt_succ M2.isLt
  have M3b : M3.val≤1 := Nat.le_of_lt_succ M3.isLt
  have M4b : M4.val≤1 := Nat.le_of_lt_succ M4.isLt
  have K2b : K2.val≤1 := Nat.le_of_lt_succ K2.isLt
  have K4b : K4.val≤1 := Nat.le_of_lt_succ K4.isLt
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 7
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7=
    ((Q rows base 2).getD 7 0+
      highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8)/10 at rec2
  rw [←old.prior.K2cut,←M2cut] at rec2
  have link2 : K2.val=(n+M2.val)/10 := rec2
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 7
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7=
    ((Q rows base 3).getD 7 0+
      highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8)/10 at rec3
  rw [←old.prior.K3cut,←M3cut] at rec3
  have link3 : K3.val=(r+M3.val)/10 := rec3
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 7
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7=
    ((Q rows base 4).getD 7 0+
      highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)/10 at rec4
  rw [←old.prior.K4cut,←M4cut] at rec4
  have link4 : K4.val=(h+M4.val)/10 := rec4
  have incoming : r=incoming3 t p n M2.val := by
    have value := take_value _ _ 8 7 (by decide) out2
    rw [take_getD _ 8 7 (by decide),q2,image2_eighth] at value
    exact value
  have picked : EighthPort p n r h K2.val K4.val M3.val M4.val s := by
    rcases port.2 with first | second
    · obtain ⟨ts,E3one,E4zero,K3one,K4zero,rnine,vnine,ps⟩ := first
      have pvalues : p=8 ∨ p=17 := by omega
      obtain ⟨xtwo,ysix,ktwo⟩ := first_old_values z t E3.val
        (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowSixth.y4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val) (2*z+A3.val) old.prior.old_port zone E3one
      have raw3 : (Q rows base 3).take 8=[9,13,1,1,11,2,9,r] := by
        have row := q3
        rw [xtwo,rnine,zone] at row
        exact row
      have raw4 : (Q rows base 4).take 8=[0,7,3,3,2,6,9,h] := by
        have row := q4
        rw [ktwo,ysix,vnine] at row
        exact row
      have himage : h=normal4 r M3.val := by
        have value := take_value _ _ 8 7 (by decide) out3
        rw [take_getD _ 8 7 (by decide),raw3,first_image3] at value
        exact value
      have simage : s=moving_nine h M4.val := by
        have value := take_value _ _ 7 6 (by decide) out4
        rw [take_getD _ 7 6 (by decide),raw4,first_image4] at value
        exact old.late.sval.trans value
      obtain ⟨rten,azero,hzero,snine,L5zero⟩ :=
        first_ports r M3.val h M4.val s L5.val rb M3b
          (link3.symm.trans K3one) (link4.symm.trans K4zero) himage simage target
      have next := incoming_ten t p n M2.val K2.val ts pvalues nb M2b K2b
        link2.symm (incoming.symm.trans rten)
      exact Or.inl ⟨pvalues,next,rten,azero,hzero,K4zero,snine⟩
    · obtain ⟨ts,E3zero,E4one,K3zero,rnine,veighteen,ps⟩ := second
      have pvalues : p=3 ∨ p=12 := by omega
      obtain ⟨xseven,yfifteen,ktwo⟩ := second_old_values z t E3.val
        (Terminal2ElevenNineLowSixth.x3 z t E2.val) (Terminal2ElevenNineLowSixth.y4 (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val) (2*z+A3.val) old.prior.old_port zone E3zero
      have raw3 : (Q rows base 3).take 8=[9,13,1,1,11,7,9,r] := by
        have row := q3
        rw [xseven,rnine,zone] at row
        exact row
      have raw4 : (Q rows base 4).take 8=[0,7,3,3,2,15,18,h] := by
        have row := q4
        rw [ktwo,yfifteen,veighteen] at row
        exact row
      have himage : h=normal4 r M3.val := by
        have value := take_value _ _ 8 7 (by decide) out3
        rw [take_getD _ 8 7 (by decide),raw3,second_image3] at value
        exact value
      have simage : s=moving_eighteen h M4.val := by
        have value := take_value _ _ 7 6 (by decide) out4
        rw [take_getD _ 7 6 (by decide),raw4,second_image4] at value
        exact old.late.sval.trans value
      have lower : 2≤r := incoming_lower t p n M2.val K2.val r
        pvalues K2b link2.symm incoming
      obtain ⟨rfour,aone,hnine,beq,svalue⟩ :=
        second_ports r M3.val h M4.val s L5.val K4.val lower M3b M4b K4b
          (link3.symm.trans K3zero) link4.symm himage simage target
      have next := incoming_four t p n M2.val K2.val ts pvalues nb M2b K2b
        link2.symm (incoming.symm.trans rfour)
      exact Or.inr ⟨pvalues,next,rfour,aone,hnine,beq,svalue⟩
  have svalues : s=8 ∨ s=9 := by
    rcases picked with first | second <;> omega
  have late_image : v=Terminal5TenSixEightSeventh.seventh7 10
      (Terminal5TenSixEightSeventh.seventh6 15 s L5.val) L6.val := by
    have image := old.late.vimage
    rw [old.late.uimage,fifteen,E5zero] at image
    exact image
  have L5zero : L5.val=0 := phase5_cut_zero s L5.val L6.val v svalues
    (Nat.le_of_lt_succ L5.isLt) (Nat.le_of_lt_succ L6.isLt)
    target late_image old.late.v_bound
  have physical_port :
      ((n=2 ∨ n=11) ∧ r=10) ∨ ((n=1 ∨ n=10) ∧ r=4) := by
    rcases picked with first | second <;> omega
  have hw9 : 9≤width := by
    by_cases wide : 9≤width
    · exact wide
    · have width8 : width=8 := by omega
      have physical2 := caps_scalar_tail width rows hc (base+2) (by omega)
      have physical3 := caps_scalar_tail width rows hc (base+3) (by omega)
      have tail2 : n=scalar (base+2) := by
        simpa only [tailDigit,width8] using physical2
      have tail3 : r=scalar (base+3) := by
        simpa only [tailDigit,width8] using physical3
      exact False.elim (physical_width_eight_impossible base n r hb physical_port tail2 tail3)
  refine ⟨n,r,h,M2,M3,M4,?_⟩
  exact {
    prior := old
    not_seven := not7
    not_sixteen := not16
    phase5_sixth := fifteen
    width_nine := hw9
    old_port := port
    nvalue := rfl
    rvalue := rfl
    hvalue := rfl
    n_bound := nb
    r_bound := rb
    h_bound := hbnd
    M2cut := M2cut
    M3cut := M3cut
    M4cut := M4cut
    link2 := link2
    link3 := link3
    link4 := link4
    old5_zero := E5zero
    target_gate := target
    q2 := q2
    q3 := q3
    q4 := q4
    q5 := by simpa only [fifteen] using old.late.entry
    image2 := out2
    image3 := out3
    image4 := out4
    incoming_image := incoming
    selected := picked
    phase5_seventh := svalues
    phase5_cut7_zero := L5zero }

theorem caps_phase2_eleven_nine_low_eight_fifteen_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 n r h : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n r h
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,old,not7,not16⟩ :=
    Terminal2ElevenNineLowEightSevenSixteen.caps_phase2_eleven_nine_low_eight_remaining_profile
      width rows hc base hb entry return5 eight
  have q15 : q=15 := old.late.prior.tval.trans fifteen
  obtain ⟨n,r,h,M2,M3,M4,full⟩ :=
    profile_fifteen_eighth width rows hc base hb z t p q s u v w x y z11 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 old not7 not16 q15
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    9≤width ∧
    EighthPort ((Q rows base 2).getD 6 0) ((Q rows base 2).getD 7 0)
      ((Q rows base 3).getD 7 0) ((Q rows base 4).getD 7 0)
      (highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)
      ((Q rows base 5).getD 6 0) ∧
    highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=0 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_eighth_profile
      width rows hc base hb entry return5 eight fifteen
  refine ⟨full.width_nine,?_,?_⟩
  · simpa only [full.prior.prior.pval,full.nvalue,full.rvalue,full.hvalue,
      full.prior.prior.K2cut,full.prior.prior.K4cut,full.M3cut,full.M4cut,
      full.prior.late.sval] using full.selected
  · exact full.prior.late.acut.symm.trans full.phase5_cut7_zero

theorem caps_phase4_fifteen_eighteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (entry : (Q rows base 4).take 8=[0,7,3,3,2,15,18,9])
    (high4 : highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8=0)
    (high5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=0) : False := by
  have low4 : lowCarryAt (Q rows base 4) (leftLow (base+4) (cut (base+4))) 8=1 := by
    change (norm ((Q rows base 4).take 8) (leftLow (base+4) (cut (base+4)))).2=1
    rw [entry]
    exact phase4_low_exit _ (leftLow_le_one _ _)
  have ports4 := edge_ports width (base+4) _ _
    (actual_edge width rows hc (base+4) (by omega))
  have len4 : (Q rows base 4).length=width := ports4.1
  have value4 : (Q rows base 4).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) entry
  have digit := highDigitAt_eq (Q rows base 4) (scalarCarry (base+4)) 7
    (by rw [len4]; omega)
  change highDigitAt (Q rows base 4) (scalarCarry (base+4)) 7=
    ((Q rows base 4).getD 7 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)%10 at digit
  have previous : highDigitAt (Q rows base 4) (scalarCarry (base+4)) (8-1)=9 := by
    simpa only [value4,high4] using digit
  have prev : base+4-1=base+3 := by omega
  have next3 : (base+3+1)%240=base+4 := by omega
  have next4 : (base+4+1)%240=base+5 := by omega
  have edge3 : edgeB width (base+4-1) (Q rows base 3) (Q rows base 4)=true := by
    simpa only [Q,prev,next3] using actual_edge width rows hc (base+3) (by omega)
  have edge4 : edgeB width (base+4) (Q rows base 4) (Q rows base 5)=true := by
    simpa only [Q,next4] using actual_edge width rows hc (base+4) (by omega)
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+4)
    (Q rows base 3) (Q rows base 4) (Q rows base 5) edge3 edge4
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    8 (by decide) hw low4 high4 (by simpa only [next4] using high5) previous

theorem profile_fifteen_seventh_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2)
    (full : ActualProfile width rows base z t p q s u v w x y z11 n r h
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4) : s=9 := by
  rcases full.selected with first | second
  · obtain ⟨_,_,_,_,_,_,snine⟩ := first
    exact snine
  · obtain ⟨ps,next,rfour,aone,hnine,beq,svalue⟩ := second
    by_cases zero : K4.val=0
    · have raw4 : (Q rows base 4).take 8=[0,7,3,3,2,15,18,9] := by
        rcases full.old_port.2 with firstOld | secondOld
        · omega
        · obtain ⟨_,E3zero,_,_,_,veighteen,_⟩ := secondOld
          obtain ⟨_,yfifteen,ktwo⟩ := second_old_values z t E3.val
            (Terminal2ElevenNineLowSixth.x3 z t E2.val)
            (Terminal2ElevenNineLowSixth.y4
              (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val)
            (2*z+A3.val) full.prior.prior.old_port full.old_port.1 E3zero
          have row := full.q4
          rw [ktwo,yfifteen,veighteen,hnine] at row
          exact row
      have middle_zero : highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8=0 :=
        full.M4cut.symm.trans (beq.trans zero)
      have target_zero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=0 :=
        full.prior.late.acut.symm.trans full.phase5_cut7_zero
      exact False.elim (caps_phase4_fifteen_eighteen_nine_excluded
        width rows hc base hb (by have hw:=full.width_nine; omega)
        raw4 middle_zero target_zero)
    · have bound : K4.val≤1 := Nat.le_of_lt_succ K4.isLt
      omega

theorem caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 n r h : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n r h
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 ∧ s=9 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_eighth_profile
      width rows hc base hb entry return5 eight fifteen
  have snine := profile_fifteen_seventh_nine width rows hc base hb
    z t p q s u v w x y z11 n r h b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full,snine⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_seventh_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    9≤width ∧ (Q rows base 5).take 7=[7,10,6,5,8,15,9] ∧
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=0 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full,snine⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
      width rows hc base hb entry return5 eight fifteen
  refine ⟨full.width_nine,?_,?_⟩
  · simpa only [snine] using full.q5
  · exact full.prior.late.acut.symm.trans full.phase5_cut7_zero

#print axioms profile_fifteen_eighth
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_eighth_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_eighth_values
#print axioms caps_phase4_fifteen_eighteen_nine_excluded
#print axioms profile_fifteen_seventh_nine
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_seventh_nine
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighth

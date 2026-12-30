import P196.W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteenAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightLateSeventhActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteen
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

/-- These are the existing phase11 return witnesses, with the same c13 fixed. -/
def LowReturnHistory (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ j : Fin 3, ∃ r11 : Fin 19, ∃ a11 b12 c13 d14 : Fin 2,
    Terminal5TenSixLowFifth.Good11Profile rows base j r11 a11 b12 c13 d14 ∧
    j.val=1 ∧ r11.val=11 ∧ a11.val=1 ∧ c13.val=0

/-- All50 prior Fin2 witnesses remain. M3 and M4 are the distinct actual
phase3 and phase4 cut8 inlets; neither replaces an old cut7 witness. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n3 n4 : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightLateSeventh.ActualProfile width rows base z t p q s u v w x y z11
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11
  source_choices : p=7 ∨ p=16
  width_eight : 8≤width
  source_fifth : z=5
  source_sixth : t=7 ∨ t=16
  source_correlations : (p=7 ∧ E2.val=0) ∨ (p=16 ∧ E2.val=1)
  K3zero : K3.val=0
  K4zero : K4.val=0
  phase5_sixth : q=15
  n3value : n3=(Q rows base 3).getD 7 0
  n4value : n4=(Q rows base 4).getD 7 0
  M3cut : M3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8
  M4cut : M4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8
  link3 : K3.val=(n3+M3.val)/10
  link4 : K4.val=(n4+M4.val)/10
  gate3 : (n3+M3.val)/10=0
  gate4 : (n4+M4.val)/10=0
  q3 : (Q rows base 3).take 8=source3 n3
  q4 : (Q rows base 4).take 8=source4 n4
  q5 : (Q rows base 5).take 7=[7,10,6,5,8,15,s]
  image3 : (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) M3.val).take 8
  image4 : (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) M4.val).take 7
  n4image : n4=eighth4 n3 M3.val
  simage : s=seventh5 n4 M4.val
  eighth_bounds : 1≤n4 ∧ n4≤9
  seventh_bounds : 10≤s ∧ s≤18
  eighth_port : EighthPort n3 M3.val M4.val n4
  cut13_zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=0
  low_return : LowReturnHistory rows base
  q13 : (Q rows base 13).take 4=[8,6,6,8]
  q14 : (Q rows base 14).take 4=[17,12,12,16]
  q15 : (Q rows base 15).take 4=[8,11,6,10]

theorem profile_seven_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t p q s u v w x y z11 : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 : Fin 2)
    (old : Terminal2ElevenNineLowEightLateSeventh.ActualProfile width rows base z t p q s u v w x y z11
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11)
    (source : p=7 ∨ p=16) :
    ∃ n3 n4 : Nat, ∃ M3 M4 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n3 n4
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 := by
  obtain ⟨zfive,tvalues,E3one,E4zero,K3zero,K4zero,r14,v9,q15,source_corr⟩ :=
    selected_source z t p E2.val E3.val E4.val K2.val K3.val K4.val
      (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val)
      (Terminal2ElevenNineLowEightSeventh.v4
        (Terminal2ElevenNineLowSixth.x3 z t E2.val)
        (Terminal2ElevenNineLowEightSeventh.r3 t p E2.val) K3.val)
      q old.prior.selected source
  obtain ⟨x12,y6,k11⟩ := old_eighth_values z t E3.val
    (Terminal2ElevenNineLowSixth.x3 z t E2.val)
    (Terminal2ElevenNineLowSixth.y4
      (Terminal2ElevenNineLowSixth.x3 z t E2.val) E3.val)
    (2*z+A3.val) old.prior.old_port zfive
  have q3seven : (Q rows base 3).take 7=[9,13,1,1,15,12,14] := by
    have row := old.prior.q3
    rw [x12,r14,zfive] at row
    exact row
  have q4seven : (Q rows base 4).take 7=[0,7,3,3,11,6,9] := by
    have row := old.prior.q4
    rw [k11,y6,v9] at row
    exact row
  have hw8 : 8≤width := old.width_eight
  have ports3 := edge_ports width (base+3) _ _
    (actual_edge width rows hc (base+3) (by omega))
  have ports4 := edge_ports width (base+4) _ _
    (actual_edge width rows hc (base+4) (by omega))
  have len3 : (Q rows base 3).length=width := ports3.1
  have len4 : (Q rows base 4).length=width := ports4.1
  let n3 := (Q rows base 3).getD 7 0
  let n4 := (Q rows base 4).getD 7 0
  have q3eight : (Q rows base 3).take 8=source3 n3 := by
    calc
      _ = (Q rows base 3).take 7++[n3] :=
        take_succ_getD _ 7 (by rw [len3]; omega)
      _ = source3 n3 := by rw [q3seven]; rfl
  have q4eight : (Q rows base 4).take 8=source4 n4 := by
    calc
      _ = (Q rows base 4).take 7++[n4] :=
        take_succ_getD _ 7 (by rw [len4]; omega)
      _ = source4 n4 := by rw [q4seven]; rfl
  obtain ⟨M3,M3cut,out3⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 3 (by decide) 8 (by decide) hw8 8 (by decide)
  change M3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8 at M3cut
  change (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) M3.val).take 8 at out3
  have n4image : n4=eighth4 n3 M3.val := by
    have value := take_value _ _ 8 7 (by decide) out3
    rw [take_getD _ 8 7 (by decide),q3eight,image3_eighth] at value
    exact value
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 7
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7=
    ((Q rows base 3).getD 7 0+
      highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8)/10 at rec3
  rw [←old.prior.K3cut,←M3cut] at rec3
  have link3 : K3.val=(n3+M3.val)/10 := rec3
  have gate3 : (n3+M3.val)/10=0 := link3.symm.trans K3zero
  obtain ⟨M4,M4cut,out4⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 4 (by decide) 8 (by decide) hw8 7 (by decide)
  change M4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8 at M4cut
  change (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) M4.val).take 7 at out4
  have simage : s=seventh5 n4 M4.val := by
    have value := take_value _ _ 7 6 (by decide) out4
    rw [take_getD _ 7 6 (by decide),q4eight,image4_seventh] at value
    exact old.late.sval.trans value
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 7
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7=
    ((Q rows base 4).getD 7 0+
      highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)/10 at rec4
  rw [←old.prior.K4cut,←M4cut] at rec4
  have link4 : K4.val=(n4+M4.val)/10 := rec4
  have gate4 : (n4+M4.val)/10=0 := link4.symm.trans K4zero
  have bounds := seventh_bounds n3 M3.val n4 M4.val gate3 n4image gate4
  have sbounds : 10≤s ∧ s≤18 := by
    rw [simage]
    exact ⟨bounds.2.2.2.1,bounds.2.2.2.2⟩
  have no_high13 :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4≠1 := by
    intro high
    rcases old.late.high_source_values high with ⟨ten,_⟩ | ⟨_,small⟩
    · omega
    · have upper : s≤9 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at small
        omega
      omega
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have high13_bound :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4≤1 :=
    ports13.2.2.2.2.1 4
  have cut13_zero :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=0 := by
    omega
  obtain ⟨j,r11,a11,b12,c13,d14,good,jone,releven,aone⟩ := old.late.prior.good11
  have czero : c13.val=0 := good.ccut.trans cut13_zero
  have low_return : LowReturnHistory rows base :=
    ⟨j,r11,a11,b12,c13,d14,good,jone,releven,aone,czero⟩
  have row14 : (Q rows base 14).take 4=[17,12,12,16] := by
    simpa only [czero] using good.q14
  have row15 : (Q rows base 15).take 4=[8,11,6,10] := by
    simpa only [czero] using good.q15
  refine ⟨n3,n4,M3,M4,?_⟩
  exact {
    prior := old
    source_choices := source
    width_eight := hw8
    source_fifth := zfive
    source_sixth := tvalues
    source_correlations := source_corr
    K3zero := K3zero
    K4zero := K4zero
    phase5_sixth := q15
    n3value := rfl
    n4value := rfl
    M3cut := M3cut
    M4cut := M4cut
    link3 := link3
    link4 := link4
    gate3 := gate3
    gate4 := gate4
    q3 := q3eight
    q4 := q4eight
    q5 := by simpa only [q15] using old.late.entry
    image3 := out3
    image4 := out4
    n4image := n4image
    simage := simage
    eighth_bounds := ⟨bounds.1,bounds.2.1⟩
    seventh_bounds := sbounds
    eighth_port := eighth_port n3 M3.val n4 M4.val gate3 n4image gate4
    cut13_zero := cut13_zero
    low_return := low_return
    q13 := good.q13
    q14 := row14
    q15 := row15 }

theorem caps_phase2_eleven_nine_low_eight_seven_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (source : (Q rows base 2).getD 6 0=7 ∨
      (Q rows base 2).getD 6 0=16) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 n3 n4 : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n3 n4
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,old⟩ :=
    Terminal2ElevenNineLowEightLateSeventh.caps_phase2_eleven_nine_low_eight_late_seventh_profile
      width rows hc base hb entry return5 eight
  have psource : p=7 ∨ p=16 := by
    simpa only [old.prior.pval] using source
  obtain ⟨n3,n4,M3,M4,full⟩ :=
    profile_seven_sixteen width rows hc base hb z t p q s u v w x y z11 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 old psource
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n3,n4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M3,M4,full⟩

theorem caps_phase2_eleven_nine_low_eight_seven_sixteen_cut13_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (source : (Q rows base 2).getD 6 0=7 ∨
      (Q rows base 2).getD 6 0=16) :
    highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=0 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n3,n4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M3,M4,full⟩ :=
    caps_phase2_eleven_nine_low_eight_seven_sixteen_profile
      width rows hc base hb entry return5 eight source
  exact full.cut13_zero

theorem caps_phase2_eleven_nine_low_eight_seven_sixteen_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (source : (Q rows base 2).getD 6 0=7 ∨
      (Q rows base 2).getD 6 0=16) :
    8≤width ∧
    highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=0 ∧
    10≤(Q rows base 5).getD 6 0 ∧ (Q rows base 5).getD 6 0≤18 ∧
    EighthPort ((Q rows base 3).getD 7 0)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)
      ((Q rows base 4).getD 7 0) ∧
    (Q rows base 14).take 4=[17,12,12,16] ∧
    (Q rows base 15).take 4=[8,11,6,10] := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n3,n4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M3,M4,full⟩ :=
    caps_phase2_eleven_nine_low_eight_seven_sixteen_profile
      width rows hc base hb entry return5 eight source
  refine ⟨full.width_eight,full.cut13_zero,?_,?_,?_,full.q14,full.q15⟩
  · simpa only [full.prior.late.sval] using full.seventh_bounds.1
  · simpa only [full.prior.late.sval] using full.seventh_bounds.2
  · simpa only [full.n3value,full.n4value,full.M3cut,full.M4cut]
      using full.eighth_port

/-- The retained R8 source inlet also rules out this whole arm, without
a phase13 assumption: its zero cut6 contradicts the new seventh lower bound. -/
theorem profile_seven_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (base z t p q s u v w x y z11 n3 n4 : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 : Fin 2)
    (full : ActualProfile width rows base z t p q s u v w x y z11 n3 n4
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4) : False := by
  have port : Terminal5TenSixEightSixth.SourcePort q E5.val :=
    full.prior.late.prior.selected.1
  have zero : E5.val=0 := by
    rcases port with ⟨ten,_⟩ | ⟨_,zero⟩
    · have fifteen := full.phase5_sixth
      omega
    · exact zero
  have link : E5.val=(s+L5.val)/10 := full.prior.late.link5
  have lower : 10≤s := full.seventh_bounds.1
  rw [zero] at link
  omega

theorem caps_phase2_eleven_nine_low_eight_seven_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (source : (Q rows base 2).getD 6 0=7 ∨
      (Q rows base 2).getD 6 0=16) : False := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n3,n4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M3,M4,full⟩ :=
    caps_phase2_eleven_nine_low_eight_seven_sixteen_profile
      width rows hc base hb entry return5 eight source
  exact profile_seven_sixteen_excluded width rows base z t p q s u v w x y z11 n3 n4
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 full

/-- The original50-witness profile remains intact after removing the sixth
SevenPort arm. No new cut is supplied to the other five arms. -/
theorem caps_phase2_eleven_nine_low_eight_remaining_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 : Fin 2,
      Terminal2ElevenNineLowEightLateSeventh.ActualProfile width rows base z t p q s u v w x y z11
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 ∧ p≠7 ∧ p≠16 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,old⟩ :=
    Terminal2ElevenNineLowEightLateSeventh.caps_phase2_eleven_nine_low_eight_late_seventh_profile
      width rows hc base hb entry return5 eight
  have no_source : ¬(p=7 ∨ p=16) := by
    intro source
    obtain ⟨n3,n4,M3,M4,full⟩ :=
      profile_seven_sixteen width rows hc base hb z t p q s u v w x y z11 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 old source
    exact profile_seven_sixteen_excluded width rows base z t p q s u v w x y z11 n3 n4
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M3 M4 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,old,
    (fun seven => no_source (Or.inl seven)),
    (fun sixteen => no_source (Or.inr sixteen))⟩

theorem caps_phase2_eleven_nine_low_eight_remaining_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    (Q rows base 2).getD 6 0∈[0,3,4,8,9,12,13,17,18] := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,old,not_seven,not_sixteen⟩ :=
    caps_phase2_eleven_nine_low_eight_remaining_profile
      width rows hc base hb entry return5 eight
  have port := old.prior.selected
  rw [←old.prior.pval]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  unfold Terminal2ElevenNineLowEightSeventh.SevenPort at port
  omega

#print axioms profile_seven_sixteen
#print axioms caps_phase2_eleven_nine_low_eight_seven_sixteen_profile
#print axioms caps_phase2_eleven_nine_low_eight_seven_sixteen_cut13_zero
#print axioms caps_phase2_eleven_nine_low_eight_seven_sixteen_values
#print axioms profile_seven_sixteen_excluded
#print axioms caps_phase2_eleven_nine_low_eight_seven_sixteen_excluded
#print axioms caps_phase2_eleven_nine_low_eight_remaining_profile
#print axioms caps_phase2_eleven_nine_low_eight_remaining_values
end W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteen

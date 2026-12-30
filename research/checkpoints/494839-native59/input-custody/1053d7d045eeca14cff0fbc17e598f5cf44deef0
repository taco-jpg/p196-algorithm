import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighthActual
import P196.W20ScalarT240.Terminal13LowFifthActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturn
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

/-- The full53-witness predecessor remains intact. The phase12 cut6 is fresh;
the phase13..17 witnesses and every literal row come from the accepted
Terminal13LowFifth actual profile, on this same base and these same rows. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFifteenEighth.ActualProfile width rows base z t p q s u v w x y z11 n r h b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4
  phase5_seventh : s=9
  phase6_seventh : u=9
  phase7_seventh : v=L6.val
  q6 : (Q rows base 6).take 7=[15,0,13,10,17,10,9]
  q7 : (Q rows base 7).take 7=[10,6,4,5,9,9,L6.val]
  tail : TailPort L6.val L7.val L9.val z11
  Uvalue : U=(Q rows base 12).getD 5 0
  M12cut : M12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6
  K13cut : K13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4
  V13value : V13.val=(Q rows base 13).getD 4 0
  A13cut : A13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5
  B14cut : B14.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 5
  C15cut : C15.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 5
  D16cut : D16.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 5
  E17cut : E17.val=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4
  q12five : (Q rows base 12).take 5=[3,14,10,5,3]
  q12 : (Q rows base 12).take 6=[3,14,10,5,3,U]
  q13 : (Q rows base 13).take 5=[8,6,6,8,V13.val]
  image11 : (Q rows base 12).take 6=
    (step 11 ((Q rows base 11).take 6) L11.val).take 6
  image12 : (Q rows base 13).take 5=
    (step 12 ((Q rows base 12).take 6) M12.val).take 5
  link12 : highCarryAt (Q rows base 12) (scalarCarry (base+12)) 5=(U+M12.val)/10
  link13 : K13.val=(V13.val+A13.val)/10
  Uimage : U=return12 z11 L11.val
  Vimage : V13.val=return13 U M12.val
  future : Terminal13LowFifth.Profile K13.val V13.val A13.val B14.val C15.val D16.val E17.val
    ((Q rows base 14).take 5) ((Q rows base 15).take 5)
    ((Q rows base 16).take 5) ((Q rows base 17).take 4)
  cover13 : Terminal13LowFifth.FifthCover K13.val V13.val A13.val
  selected : ReturnPort L6.val L7.val L9.val L11.val M12.val
    K13.val V13.val A13.val z11 U

theorem profile_fifteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h : Nat) (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenEighth.ActualProfile width rows base z t p q s u v w x y z11 n r h b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4) :
    ∃ U : Nat, ∃ M12 K13 : Fin 2, ∃ V13 : Fin 19,
    ∃ A13 B14 C15 D16 E17 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 := by
  have snine := Terminal2ElevenNineLowEightFifteenEighth.profile_fifteen_seventh_nine
    width rows hc base hb z t p q s u v w x y z11 n r h b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 full
  have hw6 : 6≤width := by have hw:=full.width_nine; omega
  have hw5 : 5≤width := by omega
  have uimage : u=Terminal5TenSixEightSeventh.seventh6 15 9 0 := by
    simpa only [full.phase5_sixth,snine,full.phase5_cut7_zero] using full.prior.late.uimage
  have vimage : v=Terminal5TenSixEightSeventh.seventh7 10 u L6.val := by
    simpa only [full.phase5_sixth,full.old5_zero,Terminal5TenSixEightSixth.u6]
      using full.prior.late.vimage
  obtain ⟨unine,vvalue,tail⟩ := tail_selected
    L6.val L7.val L8.val L9.val L10.val u v w x y z11
    (Nat.le_of_lt_succ L6.isLt) (Nat.le_of_lt_succ L7.isLt)
    (Nat.le_of_lt_succ L8.isLt) (Nat.le_of_lt_succ L9.isLt)
    (Nat.le_of_lt_succ L10.isLt)
    uimage vimage full.prior.late.wimage full.prior.late.ximage
    full.prior.late.yimage full.prior.late.zimage full.prior.late.zero_port
  have q6 : (Q rows base 6).take 7=[15,0,13,10,17,10,9] := by
    simpa only [full.phase5_sixth,full.old5_zero,Terminal5TenSixEightSixth.u6,unine]
      using full.prior.late.q6
  have q7 : (Q rows base 7).take 7=[10,6,4,5,9,9,L6.val] := by
    simpa only [vvalue] using full.prior.late.q7
  obtain ⟨goodj,goodr,gooda,goodb,goodc,goodd,good,jone,releven,aone⟩ :=
    full.prior.late.prior.good11
  have q12five : (Q rows base 12).take 5=[3,14,10,5,3] := by
    have old := good.source_case
    unfold Terminal11ZeroFiveFifthClosed.SourceCase at old
    rcases old with first | second | third | fourth
    · exact first.2.2.2
    · omega
    · omega
    · omega
  have len12 : (Q rows base 12).length=width :=
    (edge_ports width (base+12) _ _
      (actual_edge width rows hc (base+12) (by omega))).1
  let U := (Q rows base 12).getD 5 0
  have q12 : (Q rows base 12).take 6=[3,14,10,5,3,U] := by
    calc
      _ = (Q rows base 12).take 5++[U] :=
        take_succ_getD _ 5 (by rw [len12]; omega)
      _ = [3,14,10,5,3,U] := by rw [q12five]; rfl
  obtain ⟨new11,new11cut,out11⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 11 (by decide) 6 (by decide) hw6 6 (by decide)
  change new11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6 at new11cut
  change (Q rows base 12).take 6=
    (step 11 ((Q rows base 11).take 6) new11.val).take 6 at out11
  have join11 : new11.val=L11.val := new11cut.trans full.prior.late.kcut.symm
  rw [join11] at out11
  have Uimage : U=return12 z11 L11.val := by
    have value := take_value _ _ 6 5 (by decide) out11
    rw [take_getD _ 6 5 (by decide),full.prior.late.q11,image11_sixth] at value
    exact value
  obtain ⟨M12,M12cut,out12⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 12 (by decide) 6 (by decide) hw6 5 (by decide)
  change M12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6 at M12cut
  change (Q rows base 13).take 5=
    (step 12 ((Q rows base 12).take 6) M12.val).take 5 at out12
  have rec12 := highCarryAt_eq (Q rows base 12) (scalarCarry (base+12)) 5
    (by rw [len12]; omega)
  change highCarryAt (Q rows base 12) (scalarCarry (base+12)) 5=
    ((Q rows base 12).getD 5 0+highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6)/10 at rec12
  rw [←M12cut] at rec12
  have link12 : highCarryAt (Q rows base 12) (scalarCarry (base+12)) 5=(U+M12.val)/10 := rec12
  have q11three : (Q rows base 11).take 3=[1,7,5] := by
    have cropped : ((Q rows base 11).take 6).take 3=
        ([1,7,5,2,11,z11] : List Nat).take 3 :=
      congrArg (fun xs : List Nat => xs.take 3) full.prior.late.q11
    simpa only [List.take_take] using cropped
  obtain ⟨K13,V13,A13,B14,C15,D16,E17,K13cut,V13value,A13cut,B14cut,C15cut,D16cut,E17cut,q13,future⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb hw5 (1 : Fin 2) q11three
  change K13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4 at K13cut
  change V13.val=(Q rows base 13).getD 4 0 at V13value
  change A13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5 at A13cut
  change B14.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 5 at B14cut
  change C15.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 5 at C15cut
  change D16.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 5 at D16cut
  change E17.val=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4 at E17cut
  have Vimage : V13.val=return13 U M12.val := by
    have value := take_value _ _ 5 4 (by decide) out12
    rw [take_getD _ 5 4 (by decide),q12,image12_fifth] at value
    exact V13value.trans value
  have len13 : (Q rows base 13).length=width :=
    (edge_ports width (base+13) _ _
      (actual_edge width rows hc (base+13) (by omega))).1
  have rec13 := highCarryAt_eq (Q rows base 13) (scalarCarry (base+13)) 4
    (by rw [len13]; omega)
  change highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=
    ((Q rows base 13).getD 4 0+highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5)/10 at rec13
  rw [←K13cut,←V13value,←A13cut] at rec13
  have cover := Terminal13LowFifth.profile_cover
    K13.val V13.val A13.val B14.val C15.val D16.val E17.val _ _ _ _ future
  have selected := return_selected L6.val L7.val L9.val L11.val M12.val
    K13.val V13.val A13.val z11 U
    (Nat.le_of_lt_succ L9.isLt) (Nat.le_of_lt_succ L11.isLt)
    (Nat.le_of_lt_succ M12.isLt) tail Uimage Vimage cover
  exact ⟨U,M12,K13,V13,A13,B14,C15,D16,E17,{
    prior := full
    phase5_seventh := snine
    phase6_seventh := unine
    phase7_seventh := vvalue
    q6 := q6
    q7 := q7
    tail := tail
    Uvalue := rfl
    M12cut := M12cut
    K13cut := K13cut
    V13value := V13value
    A13cut := A13cut
    B14cut := B14cut
    C15cut := C15cut
    D16cut := D16cut
    E17cut := E17cut
    q12five := q12five
    q12 := q12
    q13 := q13
    image11 := out11
    image12 := out12
    link12 := link12
    link13 := rec13
    Uimage := Uimage
    Vimage := Vimage
    future := future
    cover13 := cover
    selected := selected
  }⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 n r h : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 : Fin 2,
    ∃ U : Nat, ∃ M12 K13 : Fin 2, ∃ V13 : Fin 19,
    ∃ A13 B14 C15 D16 E17 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,full⟩ :=
    Terminal2ElevenNineLowEightFifteenEighth.caps_phase2_eleven_nine_low_eight_fifteen_eighth_profile
      width rows hc base hb entry return5 eight fifteen
  obtain ⟨U,M12,K13,V13,A13,B14,C15,D16,E17,joined⟩ :=
    profile_fifteen_return width rows hc base hb z t p q s u v w x y z11 n r h b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,joined⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_return_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    9≤width ∧ ReturnPort
      (highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7)
      (highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7)
      (highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6)
      (highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6)
      (highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6)
      (highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4)
      ((Q rows base 13).getD 4 0)
      (highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5)
      ((Q rows base 11).getD 5 0) ((Q rows base 12).getD 5 0) := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_return_profile
      width rows hc base hb entry return5 eight fifteen
  have zvalue : z11=(Q rows base 11).getD 5 0 :=
    (take_value _ _ 6 5 (by decide) full.prior.prior.late.q11).symm
  refine ⟨full.prior.width_nine,?_⟩
  simpa only [full.prior.prior.late.bcut,full.prior.prior.late.ccut,
    full.prior.prior.late.icut,full.prior.prior.late.kcut,
    full.M12cut,full.K13cut,full.V13value,full.A13cut,zvalue,full.Uvalue]
    using full.selected

theorem caps_phase2_eleven_nine_low_eight_fifteen_high13_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15)
    (high13 : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1) :
    highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1 ∧
    highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1 ∧
    highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=0 ∧
    highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=0 ∧
    (Q rows base 11).getD 5 0=14 ∧ (Q rows base 12).getD 5 0=9 ∧
    (Q rows base 13).getD 4 0=
      12+highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6 ∧
    highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5+
      highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6=1 := by
  have selected := (caps_phase2_eleven_nine_low_eight_fifteen_return_values
    width rows hc base hb entry return5 eight fifteen).2
  exact high13_port _ _ _ _ _ _ _ _ _ _ selected high13

#print axioms profile_fifteen_return
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_return_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_return_values
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_high13_return
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturn

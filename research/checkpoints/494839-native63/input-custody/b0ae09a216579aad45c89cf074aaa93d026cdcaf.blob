import P196.W20ScalarT240.Terminal2ElevenNineLowEightSeventhActual
import P196.W20ScalarT240.Terminal5TenSixEightSeventhActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightLateSeventh
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue

/-- All43 original witnesses remain, with seven distinct later cut7/cut6
witnesses. The full generic R8 profile is retained beside the original. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightSeventh.ActualProfile width rows base z t p q
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4
  width_eight : 8≤width
  late : Terminal5TenSixEightSeventh.ActualProfile width rows base q s u v w x y z11
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E5 F6 G7 H8 I9 J10 L5 L6 L7 L8 L9 L10 L11

theorem profile_late_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t p q : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 : Fin 2)
    (old : Terminal2ElevenNineLowEightSeventh.ActualProfile width rows base z t p q
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4) :
    ∃ s u v w x y z11 : Nat, ∃ L5 L6 L7 L8 L9 L10 L11 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 := by
  have hw8 := Terminal2ElevenNineLowEightSeventh.profile_width_eight
    width rows hc base hb z t p q b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 old
  obtain ⟨s,u,v,w,x,y,z11,L5,L6,L7,L8,L9,L10,L11,full⟩ :=
    Terminal5TenSixEightSeventh.profile_seventh width rows hc base hb q
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E5 F6 G7 H8 I9 J10 old.late
  exact ⟨s,u,v,w,x,y,z11,L5,L6,L7,L8,L9,L10,L11,⟨old,hw8,full⟩⟩

theorem caps_phase2_eleven_nine_low_eight_late_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    ∃ b c d B C D : Fin 2, ∃ z t p q s u v w x y z11 : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 : Fin 2,
      ActualProfile width rows base z t p q s u v w x y z11
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,old,_hw8⟩ :=
    Terminal2ElevenNineLowEightSeventh.caps_phase2_eleven_nine_low_eight_seventh_profile
      width rows hc base hb entry return5 eight
  obtain ⟨s,u,v,w,x,y,z11,L5,L6,L7,L8,L9,L10,L11,full⟩ :=
    profile_late_seventh width rows hc base hb z t p q b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 old
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,full⟩

theorem caps_phase2_eleven_nine_low_eight_late_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    8≤width ∧
    ((Q rows base 7).getD 6 0=0 →
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) ∧
    ((Q rows base 7).getD 6 0=4 →
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0) ∧
    (highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      (((Q rows base 5).getD 5 0=10 ∧
        (Q rows base 5).getD 6 0∈[9,10,12,13,15,16,17,18]) ∨
       ((Q rows base 5).getD 5 0=15 ∧
        (Q rows base 5).getD 6 0∈[0,2,3,4,5,6,7,8,9]))) := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,full⟩ :=
    caps_phase2_eleven_nine_low_eight_late_seventh_profile
      width rows hc base hb entry return5 eight
  have vvalue : (Q rows base 7).getD 6 0=v :=
    take_value _ _ 7 6 (by decide) full.late.q7
  refine ⟨full.width_eight,?_,?_,?_⟩
  · intro zero
    exact full.late.ccut.symm.trans (full.late.zero_port (vvalue.symm.trans zero))
  · intro four
    exact full.late.ccut.symm.trans (full.late.four_port (vvalue.symm.trans four))
  · intro high
    simpa only [full.late.prior.tval,full.late.sval] using full.late.high_source_values high

#print axioms profile_late_seventh
#print axioms caps_phase2_eleven_nine_low_eight_late_seventh_profile
#print axioms caps_phase2_eleven_nine_low_eight_late_seventh_values
end W20ScalarT240.Terminal2ElevenNineLowEightLateSeventh

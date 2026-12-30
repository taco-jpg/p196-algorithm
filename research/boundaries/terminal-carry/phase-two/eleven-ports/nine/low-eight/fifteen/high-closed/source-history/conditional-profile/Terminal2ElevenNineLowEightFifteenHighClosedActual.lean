import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosed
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

/-- This conditional extension keeps the four new cuts distinct. The old
phase8 cut7 d and phase9 cut6 i remain tied to their original actual rows. -/
structure ColumnProfile (width : Nat) (rows : List (List Nat))
    (base R6 S7 T8 V9 d i : Nat) (A6 B7 C8 D9 : Fin 2) : Prop where
  width_nine : 9≤width
  R6value : R6=(Q rows base 6).getD 7 0
  S7value : S7=(Q rows base 7).getD 7 0
  T8value : T8=(Q rows base 8).getD 7 0
  V9value : V9=(Q rows base 9).getD 6 0
  R6bound : R6≤18
  A6cut : A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 8
  B7cut : B7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 8
  C8cut : C8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 8
  D9cut : D9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7
  old6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1
  old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1
  old8 : d=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7
  old9 : i=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6
  q6 : (Q rows base 6).take 8=[15,0,13,10,17,10,9,R6]
  q7 : (Q rows base 7).take 8=[10,6,4,5,9,9,1,S7]
  q8 : (Q rows base 8).take 8=[1,13,8,10,18,18,3,T8]
  q9 : (Q rows base 9).take 7=[5,12,9,10,18,12,V9]
  image6 : (Q rows base 7).take 8=
    (step 6 ((Q rows base 6).take 8) A6.val).take 8
  image7 : (Q rows base 8).take 8=
    (step 7 ((Q rows base 7).take 8) B7.val).take 8
  image8 : (Q rows base 9).take 7=
    (step 8 ((Q rows base 8).take 8) C8.val).take 7
  link6 : (R6+A6.val)/10=1
  link7 : (S7+B7.val)/10=1
  link8 : d=(T8+C8.val)/10
  link9 : i=(V9+D9.val)/10
  S7image : S7=eighth7 R6 A6.val
  T8image : T8=eighth8 S7 B7.val
  V9image : V9=seventh9 T8 d
  selected : R6=18 ∧ S7=9 ∧ B7.val=1 ∧ T8=9 ∧ d=C8.val ∧ V9=12+d ∧ i=1

/-- All60 original carry witnesses and the complete phase13..17 history
remain in prior. The four fresh witnesses are retained in the exact
conditional adjacent-column extension, without adding a caller premise. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFifteenReturn.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17
  columns : L6.val=1 → L7.val=1 →
    ∃ R6 S7 T8 V9 : Nat, ∃ N6 N7 N8 N9 : Fin 2,
      ColumnProfile width rows base R6 S7 T8 V9 L8.val L9.val N6 N7 N8 N9
  selected : RefinedReturnPort L6.val L7.val L9.val L11.val M12.val
    K13.val V13.val A13.val z11 U
  high13_zero : K13.val=0
  fifth_values : V13.val=4 ∨ V13.val=6 ∨ V13.val=7 ∨ V13.val=8
  both_one : L6.val=1 → L7.val=1 →
    L9.val=1 ∧ L11.val=1 ∧ z11=15 ∧ U=12 ∧ K13.val=0 ∧ V13.val=6

theorem profile_middle_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenReturn.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17)
    (h6 : L6.val=1) (h7 : L7.val=1) :
    ∃ R6 S7 T8 V9 : Nat, ∃ N6 N7 N8 N9 : Fin 2,
      ColumnProfile width rows base R6 S7 T8 V9 L8.val L9.val N6 N7 N8 N9 := by
  have hw9 := full.prior.width_nine
  have hw8 : 8≤width := by omega
  have old6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1 :=
    full.prior.prior.late.bcut.symm.trans h6
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1 :=
    full.prior.prior.late.ccut.symm.trans h7
  have wthree : w=3 := by
    have value := full.prior.prior.late.wimage
    rw [full.phase7_seventh,h6,h7] at value
    exact value
  have xtwelve : x=12 := by
    have value := full.prior.prior.late.ximage
    rw [wthree,ninth_sixth L8.val (Nat.le_of_lt_succ L8.isLt)] at value
    exact value
  have q7seven : (Q rows base 7).take 7=[10,6,4,5,9,9,1] := by
    simpa only [h6] using full.q7
  have q8seven : (Q rows base 8).take 7=[1,13,8,10,18,18,3] := by
    simpa only [wthree] using full.prior.prior.late.q8
  have q9six : (Q rows base 9).take 6=[5,12,9,10,18,12] := by
    simpa only [xtwelve] using full.prior.prior.late.q9
  have ports6 := edge_ports width (base+6) _ _
    (actual_edge width rows hc (base+6) (by omega))
  have len6 : (Q rows base 6).length=width := ports6.1
  have ports7 := edge_ports width (base+7) _ _
    (actual_edge width rows hc (base+7) (by omega))
  have len7 : (Q rows base 7).length=width := ports7.1
  have ports8 := edge_ports width (base+8) _ _
    (actual_edge width rows hc (base+8) (by omega))
  have len8 : (Q rows base 8).length=width := ports8.1
  have ports9 := edge_ports width (base+9) _ _
    (actual_edge width rows hc (base+9) (by omega))
  have len9 : (Q rows base 9).length=width := ports9.1
  let R6 := (Q rows base 6).getD 7 0
  let S7 := (Q rows base 7).getD 7 0
  let T8 := (Q rows base 8).getD 7 0
  let V9 := (Q rows base 9).getD 6 0
  have q6 : (Q rows base 6).take 8=[15,0,13,10,17,10,9,R6] := by
    calc
      _ = (Q rows base 6).take 7++[R6] :=
        take_succ_getD _ 7 (by rw [len6]; omega)
      _ = [15,0,13,10,17,10,9,R6] := by rw [full.q6]; rfl
  have q7 : (Q rows base 7).take 8=[10,6,4,5,9,9,1,S7] := by
    calc
      _ = (Q rows base 7).take 7++[S7] :=
        take_succ_getD _ 7 (by rw [len7]; omega)
      _ = [10,6,4,5,9,9,1,S7] := by rw [q7seven]; rfl
  have q8 : (Q rows base 8).take 8=[1,13,8,10,18,18,3,T8] := by
    calc
      _ = (Q rows base 8).take 7++[T8] :=
        take_succ_getD _ 7 (by rw [len8]; omega)
      _ = [1,13,8,10,18,18,3,T8] := by rw [q8seven]; rfl
  have q9 : (Q rows base 9).take 7=[5,12,9,10,18,12,V9] := by
    calc
      _ = (Q rows base 9).take 6++[V9] :=
        take_succ_getD _ 6 (by rw [len9]; omega)
      _ = [5,12,9,10,18,12,V9] := by rw [q9six]; rfl
  have R6bound : R6≤18 := ports6.2.2.1 R6
    (List.mem_of_mem_take (by rw [q6]; simp))
  obtain ⟨N6,N6cut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 8 (by decide) hw8 8 (by decide)
  change N6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 8 at N6cut
  change (Q rows base 7).take 8=
    (step 6 ((Q rows base 6).take 8) N6.val).take 8 at out6
  have S7image : S7=eighth7 R6 N6.val := by
    have value := take_value _ _ 8 7 (by decide) out6
    rw [take_getD _ 8 7 (by decide),q6,image6_eighth] at value
    exact value
  have rec6 := highCarryAt_eq (Q rows base 6) (scalarCarry (base+6)) 7
    (by rw [len6]; omega)
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=
    ((Q rows base 6).getD 7 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 8)/10 at rec6
  rw [old6,←N6cut] at rec6
  have link6 : (R6+N6.val)/10=1 := rec6.symm
  obtain ⟨N7,N7cut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 8 (by decide) hw8 8 (by decide)
  change N7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 8 at N7cut
  change (Q rows base 8).take 8=
    (step 7 ((Q rows base 7).take 8) N7.val).take 8 at out7
  have T8image : T8=eighth8 S7 N7.val := by
    have value := take_value _ _ 8 7 (by decide) out7
    rw [take_getD _ 8 7 (by decide),q7,image7_eighth] at value
    exact value
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 7
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=
    ((Q rows base 7).getD 7 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 8)/10 at rec7
  rw [old7,←N7cut] at rec7
  have link7 : (S7+N7.val)/10=1 := rec7.symm
  obtain ⟨N8,N8cut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 8 (by decide) hw8 7 (by decide)
  change N8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 8 at N8cut
  change (Q rows base 9).take 7=
    (step 8 ((Q rows base 8).take 8) N8.val).take 7 at out8
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 7
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7=
    ((Q rows base 8).getD 7 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 8)/10 at rec8
  rw [←full.prior.prior.late.dcut,←N8cut] at rec8
  have link8 : L8.val=(T8+N8.val)/10 := rec8
  have V9image : V9=seventh9 T8 L8.val := by
    have value := take_value _ _ 7 6 (by decide) out8
    rw [take_getD _ 7 6 (by decide),q8,image8_seventh,←link8] at value
    exact value
  let N9 : Fin 2 :=
    ⟨highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7,
      Nat.lt_succ_of_le (ports9.2.2.2.2.1 7)⟩
  have N9cut : N9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7 := rfl
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 6
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=
    ((Q rows base 9).getD 6 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7)/10 at rec9
  rw [←full.prior.prior.late.icut,←N9cut] at rec9
  have link9 : L9.val=(V9+N9.val)/10 := rec9
  have selected := column_selected R6 S7 T8 V9 N6.val N7.val N8.val L8.val N9.val L9.val
    R6bound (Nat.le_of_lt_succ N6.isLt) (Nat.le_of_lt_succ N7.isLt)
    (Nat.le_of_lt_succ N8.isLt) (Nat.le_of_lt_succ L8.isLt)
    (Nat.le_of_lt_succ N9.isLt) link6 link7 link8 link9 S7image T8image V9image
  exact ⟨R6,S7,T8,V9,N6,N7,N8,N9,{
    width_nine := hw9
    R6value := rfl
    S7value := rfl
    T8value := rfl
    V9value := rfl
    R6bound := R6bound
    A6cut := N6cut
    B7cut := N7cut
    C8cut := N8cut
    D9cut := N9cut
    old6 := old6
    old7 := old7
    old8 := full.prior.prior.late.dcut
    old9 := full.prior.prior.late.icut
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    image6 := out6
    image7 := out7
    image8 := out8
    link6 := link6
    link7 := link7
    link8 := link8
    link9 := link9
    S7image := S7image
    T8image := T8image
    V9image := V9image
    selected := selected
  }⟩

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenReturn.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17) :
    ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 := by
  have columns : L6.val=1 → L7.val=1 →
      ∃ R6 S7 T8 V9 : Nat, ∃ N6 N7 N8 N9 : Fin 2,
        ColumnProfile width rows base R6 S7 T8 V9 L8.val L9.val N6 N7 N8 N9 := by
    intro h6 h7
    exact profile_middle_columns width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full h6 h7
  have middle : L6.val=1 → L7.val=1 → L9.val=1 := by
    intro h6 h7
    obtain ⟨R6,S7,T8,V9,N6,N7,N8,N9,col⟩ := columns h6 h7
    exact col.selected.2.2.2.2.2.2
  have selected := return_refined L6.val L7.val L9.val L11.val M12.val
    K13.val V13.val A13.val z11 U full.selected middle
  have values := refined_values L6.val L7.val L9.val L11.val M12.val
    K13.val V13.val A13.val z11 U selected
  exact {
    prior := full
    columns := columns
    selected := selected
    high13_zero := values.1
    fifth_values := values.2
    both_one := refined_both_one L6.val L7.val L9.val L11.val M12.val
      K13.val V13.val A13.val z11 U selected
  }

theorem caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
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
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    Terminal2ElevenNineLowEightFifteenReturn.caps_phase2_eleven_nine_low_eight_fifteen_return_profile
      width rows hc base hb entry return5 eight fifteen
  have refined := profile_refined width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,refined⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_high13_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=0 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
      width rows hc base hb entry return5 eight fifteen
  exact full.prior.K13cut.symm.trans full.high13_zero

theorem caps_phase2_eleven_nine_low_eight_fifteen_fifth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15) :
    (Q rows base 13).getD 4 0=4 ∨ (Q rows base 13).getD 4 0=6 ∨
    (Q rows base 13).getD 4 0=7 ∨ (Q rows base 13).getD 4 0=8 := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
      width rows hc base hb entry return5 eight fifteen
  simpa only [full.prior.V13value] using full.fifth_values

#print axioms profile_middle_columns
#print axioms profile_refined
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_high13_zero
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_fifth_cover
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosed

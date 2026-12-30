import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13SixthAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedActual
import P196.W20ScalarT240.Terminal13LowSixZeroExcluded

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13Sixth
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

/-- The original conditional6..9 attachment is retained. All eight new
cuts in the combined extension keep their actual row and depth. -/
structure ColumnProfile (width : Nat) (rows : List (List Nat))
    (base R6 S7 T8 V9 R10 S11 T12 Y13 d i j m a : Nat)
    (N6 N7 N8 N9 N10 N11 N12 N13 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFifteenHighClosed.ColumnProfile
    width rows base R6 S7 T8 V9 d i N6 N7 N8 N9
  R10value : R10=(Q rows base 10).getD 6 0
  S11value : S11=(Q rows base 11).getD 6 0
  T12value : T12=(Q rows base 12).getD 6 0
  Y13value : Y13=(Q rows base 13).getD 5 0
  N10cut : N10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 7
  N11cut : N11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7
  N12cut : N12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7
  N13cut : N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6
  old10 : j=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6
  old11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=1
  old12 : m=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6
  old13 : a=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5
  a_one : a=1
  q9 : (Q rows base 9).take 7=[5,12,9,10,18,12,12+d]
  q10 : (Q rows base 10).take 7=[11,5,0,2,18,6,R10]
  q11 : (Q rows base 11).take 7=[1,7,5,2,11,15,S11]
  q12 : (Q rows base 12).take 7=[3,14,10,5,3,12,T12]
  q13 : (Q rows base 13).take 6=[8,6,6,8,6,Y13]
  image9 : (Q rows base 10).take 7=
    (step 9 ((Q rows base 9).take 7) N9.val).take 7
  image10 : (Q rows base 11).take 7=
    (step 10 ((Q rows base 10).take 7) N10.val).take 7
  image11 : (Q rows base 12).take 7=
    (step 11 ((Q rows base 11).take 7) N11.val).take 7
  image12 : (Q rows base 13).take 6=
    (step 12 ((Q rows base 12).take 7) N12.val).take 6
  link10 : j=(R10+N10.val)/10
  link11 : (S11+N11.val)/10=1
  link12 : m=(T12+N12.val)/10
  link13 : a=(Y13+N13.val)/10
  R10image : R10=seventh10 (12+d) N9.val
  S11image : S11=seventh11 R10 N10.val
  T12image : T12=seventh12 S11 N11.val
  Y13image : Y13=sixth13 T12 m
  selected : Port d N9.val N11.val m R10 S11 T12 Y13 j N13.val
  sixth_values : m=0 ∧ j=0 ∧ (Y13=9 ∨ Y13=10 ∨ Y13=11)

structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17
  six_cut_one : V13.val=6 → A13.val=1
  columns : L6.val=1 → L7.val=1 →
    ∃ R6 S7 T8 V9 R10 S11 T12 Y13 : Nat,
    ∃ N6 N7 N8 N9 N10 N11 N12 N13 : Fin 2,
      ColumnProfile width rows base R6 S7 T8 V9 R10 S11 T12 Y13
        L8.val L9.val L10.val M12.val A13.val N6 N7 N8 N9 N10 N11 N12 N13
  both_one : L6.val=1 → L7.val=1 →
    M12.val=0 ∧ L10.val=0 ∧
      ((Q rows base 13).getD 5 0=9 ∨
       (Q rows base 13).getD 5 0=10 ∨
       (Q rows base 13).getD 5 0=11)

theorem caps_phase13_six_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (Q rows base 11).take 3=[1,7,5])
    (six : (Q rows base 13).getD 4 0=6) :
    highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=1 := by
  have bound : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5≤1 :=
    (edge_ports width (base+13) _ _
      (actual_edge width rows hc (base+13) (by omega))).2.2.2.2.1 5
  by_cases zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=0
  · exact False.elim (Terminal13LowSixZero.caps_phase13_six_low_cut_excluded
      width rows hc base hb hw (1 : Fin 2) entry six zero)
  · omega

theorem profile_six_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17)
    (six : V13.val=6) : A13.val=1 := by
  have hw := full.prior.prior.width_nine
  have entry : (Q rows base 11).take 3=[1,7,5] := by
    have cropped := congrArg (fun xs : List Nat => xs.take 3)
      full.prior.prior.prior.late.q11
    simpa only [List.take_take] using cropped
  have actual_six : (Q rows base 13).getD 4 0=6 :=
    full.prior.V13value.symm.trans six
  exact full.prior.A13cut.trans
    (caps_phase13_six_cut_one width rows hc base hb (by omega) entry actual_six)

theorem profile_both_one_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17)
    (h6 : L6.val=1) (h7 : L7.val=1) :
    ∃ R6 S7 T8 V9 R10 S11 T12 Y13 : Nat,
    ∃ N6 N7 N8 N9 N10 N11 N12 N13 : Fin 2,
      ColumnProfile width rows base R6 S7 T8 V9 R10 S11 T12 Y13
        L8.val L9.val L10.val M12.val A13.val N6 N7 N8 N9 N10 N11 N12 N13 := by
  have hw9 := full.prior.prior.width_nine
  have hw7 : 7≤width := by omega
  obtain ⟨ione,kone,zfifteen,Utwelve,Kzero,Vsix⟩ := full.both_one h6 h7
  obtain ⟨R6,S7,T8,V9,N6,N7,N8,N9,middle⟩ := full.columns h6 h7
  have Aone : A13.val=1 := profile_six_cut_one
    width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full Vsix
  have V9image : V9=12+L8.val := middle.selected.2.2.2.2.2.1
  have q9 : (Q rows base 9).take 7=[5,12,9,10,18,12,12+L8.val] := by
    simpa only [V9image] using middle.q9
  have xtwelve : x=12 := by
    have left : (Q rows base 9).getD 5 0=x :=
      take_value _ _ 6 5 (by decide) full.prior.prior.prior.late.q9
    have right : (Q rows base 9).getD 5 0=12 :=
      take_value _ _ 7 5 (by decide) middle.q9
    exact left.symm.trans right
  have ysix : y=6 := by
    have value := full.prior.prior.prior.late.yimage
    rw [xtwelve,ione] at value
    exact value
  have q10six : (Q rows base 10).take 6=[11,5,0,2,18,6] := by
    simpa only [ysix] using full.prior.prior.prior.late.q10
  have q11six : (Q rows base 11).take 6=[1,7,5,2,11,15] := by
    simpa only [zfifteen] using full.prior.prior.prior.late.q11
  have q12six : (Q rows base 12).take 6=[3,14,10,5,3,12] := by
    simpa only [Utwelve] using full.prior.q12
  have q13five : (Q rows base 13).take 5=[8,6,6,8,6] := by
    simpa only [Vsix] using full.prior.q13
  have ports10 := edge_ports width (base+10) _ _
    (actual_edge width rows hc (base+10) (by omega))
  have len10 : (Q rows base 10).length=width := ports10.1
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have len11 : (Q rows base 11).length=width := ports11.1
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (by omega))
  have len12 : (Q rows base 12).length=width := ports12.1
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have len13 : (Q rows base 13).length=width := ports13.1
  let R10 := (Q rows base 10).getD 6 0
  let S11 := (Q rows base 11).getD 6 0
  let T12 := (Q rows base 12).getD 6 0
  let Y13 := (Q rows base 13).getD 5 0
  have q10 : (Q rows base 10).take 7=[11,5,0,2,18,6,R10] := by
    calc
      _ = (Q rows base 10).take 6++[R10] :=
        take_succ_getD _ 6 (by rw [len10]; omega)
      _ = [11,5,0,2,18,6,R10] := by rw [q10six]; rfl
  have q11 : (Q rows base 11).take 7=[1,7,5,2,11,15,S11] := by
    calc
      _ = (Q rows base 11).take 6++[S11] :=
        take_succ_getD _ 6 (by rw [len11]; omega)
      _ = [1,7,5,2,11,15,S11] := by rw [q11six]; rfl
  have q12 : (Q rows base 12).take 7=[3,14,10,5,3,12,T12] := by
    calc
      _ = (Q rows base 12).take 6++[T12] :=
        take_succ_getD _ 6 (by rw [len12]; omega)
      _ = [3,14,10,5,3,12,T12] := by rw [q12six]; rfl
  have q13 : (Q rows base 13).take 6=[8,6,6,8,6,Y13] := by
    calc
      _ = (Q rows base 13).take 5++[Y13] :=
        take_succ_getD _ 5 (by rw [len13]; omega)
      _ = [8,6,6,8,6,Y13] := by rw [q13five]; rfl
  obtain ⟨fresh9,fresh9cut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 7 (by decide) hw7 7 (by decide)
  change fresh9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7 at fresh9cut
  change (Q rows base 10).take 7=
    (step 9 ((Q rows base 9).take 7) fresh9.val).take 7 at out9
  have join9 : fresh9.val=N9.val := fresh9cut.trans middle.D9cut.symm
  rw [join9] at out9
  have R10image : R10=seventh10 (12+L8.val) N9.val := by
    have value := take_value _ _ 7 6 (by decide) out9
    rw [take_getD _ 7 6 (by decide),q9,image9_seventh] at value
    exact value
  obtain ⟨N10,N10cut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 7 (by decide) hw7 7 (by decide)
  change N10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 7 at N10cut
  change (Q rows base 11).take 7=
    (step 10 ((Q rows base 10).take 7) N10.val).take 7 at out10
  have S11image : S11=seventh11 R10 N10.val := by
    have value := take_value _ _ 7 6 (by decide) out10
    rw [take_getD _ 7 6 (by decide),q10,image10_seventh] at value
    exact value
  have old10 : L10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6 :=
    full.prior.prior.prior.late.jcut
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 6
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6=
    ((Q rows base 10).getD 6 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 7)/10 at rec10
  rw [←old10,←N10cut] at rec10
  have link10 : L10.val=(R10+N10.val)/10 := rec10
  obtain ⟨N11,N11cut,out11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 7 (by decide) hw7 7 (by decide)
  change N11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7 at N11cut
  change (Q rows base 12).take 7=
    (step 11 ((Q rows base 11).take 7) N11.val).take 7 at out11
  have T12image : T12=seventh12 S11 N11.val := by
    have value := take_value _ _ 7 6 (by decide) out11
    rw [take_getD _ 7 6 (by decide),q11,image11_seventh] at value
    exact value
  have old11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=1 :=
    full.prior.prior.prior.late.kcut.symm.trans kone
  have rec11 := highCarryAt_eq (Q rows base 11) (scalarCarry (base+11)) 6
    (by rw [len11]; omega)
  change highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=
    ((Q rows base 11).getD 6 0+highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7)/10 at rec11
  rw [old11,←N11cut] at rec11
  have link11 : (S11+N11.val)/10=1 := rec11.symm
  obtain ⟨N12,N12cut,out12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 7 (by decide) hw7 6 (by decide)
  change N12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7 at N12cut
  change (Q rows base 13).take 6=
    (step 12 ((Q rows base 12).take 7) N12.val).take 6 at out12
  have rec12 := highCarryAt_eq (Q rows base 12) (scalarCarry (base+12)) 6
    (by rw [len12]; omega)
  change highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6=
    ((Q rows base 12).getD 6 0+highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7)/10 at rec12
  rw [←full.prior.M12cut,←N12cut] at rec12
  have link12 : M12.val=(T12+N12.val)/10 := rec12
  have Y13image : Y13=sixth13 T12 M12.val := by
    have value := take_value _ _ 6 5 (by decide) out12
    rw [take_getD _ 6 5 (by decide),q12,image12_sixth] at value
    change Y13=sixth13 T12 ((T12+N12.val)/10) at value
    rw [←link12] at value
    exact value
  let N13 : Fin 2 :=
    ⟨highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6,
      by have bound := ports13.2.2.2.2.1 6; omega⟩
  have N13cut : N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6 := rfl
  have rec13 := highCarryAt_eq (Q rows base 13) (scalarCarry (base+13)) 5
    (by rw [len13]; omega)
  change highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=
    ((Q rows base 13).getD 5 0+highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6)/10 at rec13
  rw [←full.prior.A13cut,←N13cut] at rec13
  have link13 : A13.val=(Y13+N13.val)/10 := rec13
  have ports := selected L8.val N9.val N10.val N11.val N12.val N13.val
    M12.val R10 S11 T12 Y13 L10.val
    (Nat.le_of_lt_succ L8.isLt) (Nat.le_of_lt_succ N9.isLt)
    (Nat.le_of_lt_succ N10.isLt) (Nat.le_of_lt_succ N11.isLt)
    (Nat.le_of_lt_succ N12.isLt) (Nat.le_of_lt_succ N13.isLt)
    R10image S11image T12image link10 link12 Y13image (link13.symm.trans Aone)
  have values := sixth_values L8.val N9.val N11.val M12.val
    R10 S11 T12 Y13 L10.val N13.val (Nat.le_of_lt_succ N11.isLt) ports
  refine ⟨R6,S7,T8,V9,R10,S11,T12,Y13,N6,N7,N8,N9,N10,N11,N12,N13,?_⟩
  exact {
    prior := middle
    R10value := rfl
    S11value := rfl
    T12value := rfl
    Y13value := rfl
    N10cut := N10cut
    N11cut := N11cut
    N12cut := N12cut
    N13cut := N13cut
    old10 := old10
    old11 := old11
    old12 := full.prior.M12cut
    old13 := full.prior.A13cut
    a_one := Aone
    q9 := q9
    q10 := q10
    q11 := q11
    q12 := q12
    q13 := q13
    image9 := out9
    image10 := out10
    image11 := out11
    image12 := out12
    link10 := link10
    link11 := link11
    link12 := link12
    link13 := link13
    R10image := R10image
    S11image := S11image
    T12image := T12image
    Y13image := Y13image
    selected := ports
    sixth_values := values }

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17) :
    ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 := by
  have columns : L6.val=1 → L7.val=1 →
      ∃ R6 S7 T8 V9 R10 S11 T12 Y13 : Nat,
      ∃ N6 N7 N8 N9 N10 N11 N12 N13 : Fin 2,
        ColumnProfile width rows base R6 S7 T8 V9 R10 S11 T12 Y13
          L8.val L9.val L10.val M12.val A13.val N6 N7 N8 N9 N10 N11 N12 N13 := by
    intro h6 h7
    exact profile_both_one_columns width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full h6 h7
  have both : L6.val=1 → L7.val=1 →
      M12.val=0 ∧ L10.val=0 ∧
        ((Q rows base 13).getD 5 0=9 ∨
         (Q rows base 13).getD 5 0=10 ∨
         (Q rows base 13).getD 5 0=11) := by
    intro h6 h7
    obtain ⟨R6,S7,T8,V9,R10,S11,T12,Y13,N6,N7,N8,N9,N10,N11,N12,N13,col⟩ :=
      columns h6 h7
    simpa only [col.Y13value] using col.sixth_values
  exact {
    prior := full
    six_cut_one := profile_six_cut_one width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full
    columns := columns
    both_one := both }

theorem caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile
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
    Terminal2ElevenNineLowEightFifteenHighClosed.caps_phase2_eleven_nine_low_eight_fifteen_refined_profile
      width rows hc base hb entry return5 eight fifteen
  have refined := profile_refined width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,refined⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_both_one_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15)
    (high6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1)
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) :
    highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6=0 ∧
    highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6=0 ∧
      ((Q rows base 13).getD 5 0=9 ∨
       (Q rows base 13).getD 5 0=10 ∨
       (Q rows base 13).getD 5 0=11) := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile
      width rows hc base hb entry return5 eight fifteen
  have h6 : L6.val=1 := full.prior.prior.prior.prior.late.bcut.trans high6
  have h7 : L7.val=1 := full.prior.prior.prior.prior.late.ccut.trans high7
  obtain ⟨mzero,jzero,values⟩ := full.both_one h6 h7
  exact ⟨full.prior.prior.M12cut.symm.trans mzero,
    full.prior.prior.prior.prior.late.jcut.symm.trans jzero,values⟩

#print axioms caps_phase13_six_cut_one
#print axioms profile_six_cut_one
#print axioms profile_both_one_columns
#print axioms profile_refined
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_both_one_sixth
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13Sixth

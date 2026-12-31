import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenFourAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13SixthActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenFour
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

/-- Every new coordinate and inlet is the actual one on the retained rows.
The old12/14/15/16/17 carries are not identified with the fresh cuts. -/
structure ColumnProfile (width : Nat) (rows : List (List Nat))
    (base S11 T12 Y13 R14 S15 T16 U17 m b c d e : Nat)
    (J11 J12 N13 N14 N15 N16 N17 : Fin 2) : Prop where
  S11value : S11=(Q rows base 11).getD 6 0
  T12value : T12=(Q rows base 12).getD 6 0
  Y13value : Y13=(Q rows base 13).getD 5 0
  R14value : R14=(Q rows base 14).getD 5 0
  S15value : S15=(Q rows base 15).getD 5 0
  T16value : T16=(Q rows base 16).getD 5 0
  U17value : U17=(Q rows base 17).getD 4 0
  J11cut : J11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7
  J12cut : J12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7
  N13cut : N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6
  N14cut : N14.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 6
  N15cut : N15.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 6
  N16cut : N16.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 6
  N17cut : N17.val=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 5
  old11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=0
  old12 : m=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6
  old13 : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=0
  old14 : b=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 5
  old15 : c=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 5
  old16 : d=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 5
  old17 : e=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4
  q11 : (Q rows base 11).take 7=[1,7,5,2,11,10,S11]
  q12 : (Q rows base 12).take 7=[3,14,10,5,3,1,T12]
  q13 : (Q rows base 13).take 6=[8,6,6,8,4,Y13]
  q14 : (Q rows base 14).take 6=[17,12,12,16,8,R14]
  q15 : (Q rows base 15).take 6=[8,11,6,10,15,S15]
  q16 : (Q rows base 16).take 6=[17,2,14,1,11+c,T16]
  q17 : (Q rows base 17).take 5=[10,7,6,3+c,U17]
  image11 : (Q rows base 12).take 7=(step 11 ((Q rows base 11).take 7) J11.val).take 7
  image12 : (Q rows base 13).take 6=(step 12 ((Q rows base 12).take 7) J12.val).take 6
  image13 : (Q rows base 14).take 6=(step 13 ((Q rows base 13).take 6) N13.val).take 6
  image14 : (Q rows base 15).take 6=(step 14 ((Q rows base 14).take 6) N14.val).take 6
  image15 : (Q rows base 16).take 6=(step 15 ((Q rows base 15).take 6) N15.val).take 6
  image16 : (Q rows base 17).take 5=(step 16 ((Q rows base 16).take 6) N16.val).take 5
  link11 : (S11+J11.val)/10=0
  link12 : m=(T12+J12.val)/10
  link13 : (Y13+N13.val)/10=0
  link14 : b=(R14+N14.val)/10
  link15 : c=(S15+N15.val)/10
  link16 : d=(T16+N16.val)/10
  link17 : e=(U17+N17.val)/10
  T12image : T12=seventh12 S11 J11.val
  Y13image : Y13=sixth13 T12 J12.val
  R14image : R14=sixth14 Y13 N13.val
  S15image : S15=sixth15 R14 N14.val
  T16image : T16=sixth16 S15 N15.val
  U17image : U17=fifth17 T16 c N16.val
  Y13lower : 2≤Y13
  C15one : c=1
  E17zero : e=0

/-- The complete prior60-bit profile and its previous conditional columns
are retained. The V13four arm adds seven separate actual cuts. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17
  four_columns : V13.val=4 →
    ∃ S11 T12 Y13 R14 S15 T16 U17 : Nat,
    ∃ J11 J12 N13 N14 N15 N16 N17 : Fin 2,
      ColumnProfile width rows base S11 T12 Y13 R14 S15 T16 U17
        M12.val B14.val C15.val D16.val E17.val J11 J12 N13 N14 N15 N16 N17
  four_target : V13.val=4 →
    C15.val=1 ∧ E17.val=0 ∧ (Q rows base 17).take 4=[10,7,6,4]

theorem profile_four_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17)
    (hfour : V13.val=4) :
    ∃ S11 T12 Y13 R14 S15 T16 U17 : Nat,
    ∃ J11 J12 N13 N14 N15 N16 N17 : Fin 2,
      ColumnProfile width rows base S11 T12 Y13 R14 S15 T16 U17
        M12.val B14.val C15.val D16.val E17.val J11 J12 N13 N14 N15 N16 N17 := by
  have hw9 := full.prior.prior.prior.width_nine
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have selected := full.prior.selected
  have facts : L11.val=0 ∧ z11=10 ∧ U=1 ∧ A13.val=0 := by
    unfold Terminal2ElevenNineLowEightFifteenHighClosed.RefinedReturnPort at selected
    omega
  obtain ⟨kzero,zten,Uone,Azero⟩ := facts
  have Kzero := full.prior.high13_zero
  have future : Terminal13LowFifth.Profile 0 4 0 B14.val C15.val D16.val E17.val
      ((Q rows base 14).take 5) ((Q rows base 15).take 5)
      ((Q rows base 16).take 5) ((Q rows base 17).take 4) := by
    simpa only [Kzero,hfour,Azero] using full.prior.prior.future
  obtain ⟨ports,q14five,q15five,q16five,q17four⟩ :=
    four_history B14.val C15.val D16.val E17.val _ _ _ _ future
  have q11six : (Q rows base 11).take 6=[1,7,5,2,11,10] := by
    simpa only [zten] using full.prior.prior.prior.prior.late.q11
  have q12six : (Q rows base 12).take 6=[3,14,10,5,3,1] := by
    simpa only [Uone] using full.prior.prior.q12
  have q13five : (Q rows base 13).take 5=[8,6,6,8,4] := by
    simpa only [hfour] using full.prior.prior.q13
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have len11 : (Q rows base 11).length=width := ports11.1
  let S11 := (Q rows base 11).getD 6 0
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (by omega))
  have len12 : (Q rows base 12).length=width := ports12.1
  let T12 := (Q rows base 12).getD 6 0
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have len13 : (Q rows base 13).length=width := ports13.1
  let Y13 := (Q rows base 13).getD 5 0
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (by omega))
  have len14 : (Q rows base 14).length=width := ports14.1
  let R14 := (Q rows base 14).getD 5 0
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (by omega))
  have len15 : (Q rows base 15).length=width := ports15.1
  let S15 := (Q rows base 15).getD 5 0
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (by omega))
  have len16 : (Q rows base 16).length=width := ports16.1
  let T16 := (Q rows base 16).getD 5 0
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have len17 : (Q rows base 17).length=width := ports17.1
  let U17 := (Q rows base 17).getD 4 0
  have q11 : (Q rows base 11).take 7=[1,7,5,2,11,10,S11] := by
    calc
      _ = (Q rows base 11).take 6++[S11] :=
        take_succ_getD _ 6 (by rw [len11]; omega)
      _ = [1,7,5,2,11,10,S11] := by rw [q11six]; rfl
  have q12 : (Q rows base 12).take 7=[3,14,10,5,3,1,T12] := by
    calc
      _ = (Q rows base 12).take 6++[T12] :=
        take_succ_getD _ 6 (by rw [len12]; omega)
      _ = [3,14,10,5,3,1,T12] := by rw [q12six]; rfl
  have q13 : (Q rows base 13).take 6=[8,6,6,8,4,Y13] := by
    calc
      _ = (Q rows base 13).take 5++[Y13] :=
        take_succ_getD _ 5 (by rw [len13]; omega)
      _ = [8,6,6,8,4,Y13] := by rw [q13five]; rfl
  have q14 : (Q rows base 14).take 6=[17,12,12,16,8,R14] := by
    calc
      _ = (Q rows base 14).take 5++[R14] :=
        take_succ_getD _ 5 (by rw [len14]; omega)
      _ = [17,12,12,16,8,R14] := by rw [q14five]; rfl
  have q15 : (Q rows base 15).take 6=[8,11,6,10,15,S15] := by
    calc
      _ = (Q rows base 15).take 5++[S15] :=
        take_succ_getD _ 5 (by rw [len15]; omega)
      _ = [8,11,6,10,15,S15] := by rw [q15five]; rfl
  have q16 : (Q rows base 16).take 6=[17,2,14,1,11+C15.val,T16] := by
    calc
      _ = (Q rows base 16).take 5++[T16] :=
        take_succ_getD _ 5 (by rw [len16]; omega)
      _ = [17,2,14,1,11+C15.val,T16] := by rw [q16five]; rfl
  have q17 : (Q rows base 17).take 5=[10,7,6,3+C15.val,U17] := by
    calc
      _ = (Q rows base 17).take 4++[U17] :=
        take_succ_getD _ 4 (by rw [len17]; omega)
      _ = [10,7,6,3+C15.val,U17] := by rw [q17four]; rfl
  obtain ⟨J11,J11cut,out11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 7 (by decide) hw7 7 (by decide)
  change J11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7 at J11cut
  change (Q rows base 12).take 7=
    (step 11 ((Q rows base 11).take 7) J11.val).take 7 at out11
  have T12image : T12=seventh12 S11 J11.val := by
    have value := take_value _ _ 7 6 (by decide) out11
    rw [take_getD _ 7 6 (by decide),q11,image11_seventh] at value
    exact value
  obtain ⟨J12,J12cut,out12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 7 (by decide) hw7 6 (by decide)
  change J12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7 at J12cut
  change (Q rows base 13).take 6=
    (step 12 ((Q rows base 12).take 7) J12.val).take 6 at out12
  have Y13image : Y13=sixth13 T12 J12.val := by
    have value := take_value _ _ 6 5 (by decide) out12
    rw [take_getD _ 6 5 (by decide),q12,image12_sixth] at value
    exact value
  obtain ⟨N13,N13cut,out13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw6 6 (by decide)
  change N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6 at N13cut
  change (Q rows base 14).take 6=
    (step 13 ((Q rows base 13).take 6) N13.val).take 6 at out13
  have R14image : R14=sixth14 Y13 N13.val := by
    have value := take_value _ _ 6 5 (by decide) out13
    rw [take_getD _ 6 5 (by decide),q13,image13_sixth] at value
    exact value
  obtain ⟨N14,N14cut,out14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw6 6 (by decide)
  change N14.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 6 at N14cut
  change (Q rows base 15).take 6=
    (step 14 ((Q rows base 14).take 6) N14.val).take 6 at out14
  have S15image : S15=sixth15 R14 N14.val := by
    have value := take_value _ _ 6 5 (by decide) out14
    rw [take_getD _ 6 5 (by decide),q14,image14_sixth] at value
    exact value
  obtain ⟨N15,N15cut,out15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw6 6 (by decide)
  change N15.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 6 at N15cut
  change (Q rows base 16).take 6=
    (step 15 ((Q rows base 15).take 6) N15.val).take 6 at out15
  have T16image : T16=sixth16 S15 N15.val := by
    have value := take_value _ _ 6 5 (by decide) out15
    rw [take_getD _ 6 5 (by decide),q15,image15_sixth] at value
    exact value
  obtain ⟨N16,N16cut,out16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw6 5 (by decide)
  change N16.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 6 at N16cut
  change (Q rows base 17).take 5=
    (step 16 ((Q rows base 16).take 6) N16.val).take 5 at out16
  have U17image : U17=fifth17 T16 C15.val N16.val := by
    have value := take_value _ _ 5 4 (by decide) out16
    rw [take_getD _ 5 4 (by decide),q16,image16_fifth] at value
    exact value
  let N17 : Fin 2 :=
    ⟨highCarryAt (Q rows base 17) (scalarCarry (base+17)) 5,
      by have bound := ports17.2.2.2.2.1 5; omega⟩
  have N17cut : N17.val=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 5 := rfl
  have old11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=0 :=
    full.prior.prior.prior.prior.late.kcut.symm.trans kzero
  have old13 : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=0 :=
    full.prior.prior.A13cut.symm.trans Azero
  have rec11 := highCarryAt_eq (Q rows base 11) (scalarCarry (base+11)) 6
    (by rw [len11]; omega)
  change highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6=
    ((Q rows base 11).getD 6 0+highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7)/10 at rec11
  rw [old11,←J11cut] at rec11
  have link11 : (S11+J11.val)/10=0 := rec11.symm
  have rec12 := highCarryAt_eq (Q rows base 12) (scalarCarry (base+12)) 6
    (by rw [len12]; omega)
  change highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6=
    ((Q rows base 12).getD 6 0+highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7)/10 at rec12
  rw [←full.prior.prior.M12cut,←J12cut] at rec12
  have link12 : M12.val=(T12+J12.val)/10 := rec12
  have rec13 := highCarryAt_eq (Q rows base 13) (scalarCarry (base+13)) 5
    (by rw [len13]; omega)
  change highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=
    ((Q rows base 13).getD 5 0+highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6)/10 at rec13
  rw [old13,←N13cut] at rec13
  have link13 : (Y13+N13.val)/10=0 := rec13.symm
  have rec14 := highCarryAt_eq (Q rows base 14) (scalarCarry (base+14)) 5
    (by rw [len14]; omega)
  change highCarryAt (Q rows base 14) (scalarCarry (base+14)) 5=
    ((Q rows base 14).getD 5 0+highCarryAt (Q rows base 14) (scalarCarry (base+14)) 6)/10 at rec14
  rw [←full.prior.prior.B14cut,←N14cut] at rec14
  have link14 : B14.val=(R14+N14.val)/10 := rec14
  have rec15 := highCarryAt_eq (Q rows base 15) (scalarCarry (base+15)) 5
    (by rw [len15]; omega)
  change highCarryAt (Q rows base 15) (scalarCarry (base+15)) 5=
    ((Q rows base 15).getD 5 0+highCarryAt (Q rows base 15) (scalarCarry (base+15)) 6)/10 at rec15
  rw [←full.prior.prior.C15cut,←N15cut] at rec15
  have link15 : C15.val=(S15+N15.val)/10 := rec15
  have rec16 := highCarryAt_eq (Q rows base 16) (scalarCarry (base+16)) 5
    (by rw [len16]; omega)
  change highCarryAt (Q rows base 16) (scalarCarry (base+16)) 5=
    ((Q rows base 16).getD 5 0+highCarryAt (Q rows base 16) (scalarCarry (base+16)) 6)/10 at rec16
  rw [←full.prior.prior.D16cut,←N16cut] at rec16
  have link16 : D16.val=(T16+N16.val)/10 := rec16
  have rec17 := highCarryAt_eq (Q rows base 17) (scalarCarry (base+17)) 4
    (by rw [len17]; omega)
  change highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4=
    ((Q rows base 17).getD 4 0+highCarryAt (Q rows base 17) (scalarCarry (base+17)) 5)/10 at rec17
  rw [←full.prior.prior.E17cut,←N17cut] at rec17
  have link17 : E17.val=(U17+N17.val)/10 := rec17
  have Y13lower : 2≤Y13 := incoming_lower S11 J11.val T12 J12.val Y13
    (Nat.le_of_lt_succ J11.isLt) (Nat.le_of_lt_succ J12.isLt)
    link11 T12image Y13image
  have C15one : C15.val=1 := by
    by_cases czero : C15.val=0
    · have E17one : E17.val=1 := by
        rcases ports with left | right <;> omega
      exact False.elim (outgoing_zero_excluded
        Y13 N13.val N14.val N15.val N16.val N17.val R14 S15 T16 U17
        (Nat.le_of_lt_succ N13.isLt) (Nat.le_of_lt_succ N14.isLt)
        (Nat.le_of_lt_succ N15.isLt) (Nat.le_of_lt_succ N16.isLt)
        (Nat.le_of_lt_succ N17.isLt) Y13lower link13 R14image S15image
        (link15.symm.trans czero) T16image
        (by simpa only [czero] using U17image) (link17.symm.trans E17one))
    · have bound : C15.val≤1 := Nat.le_of_lt_succ C15.isLt
      omega
  have E17zero : E17.val=0 := by
    rcases ports with left | right <;> omega
  refine ⟨S11,T12,Y13,R14,S15,T16,U17,J11,J12,N13,N14,N15,N16,N17,?_⟩
  exact {
    S11value := rfl
    T12value := rfl
    Y13value := rfl
    R14value := rfl
    S15value := rfl
    T16value := rfl
    U17value := rfl
    J11cut := J11cut
    J12cut := J12cut
    N13cut := N13cut
    N14cut := N14cut
    N15cut := N15cut
    N16cut := N16cut
    N17cut := N17cut
    old11 := old11
    old12 := full.prior.prior.M12cut
    old13 := old13
    old14 := full.prior.prior.B14cut
    old15 := full.prior.prior.C15cut
    old16 := full.prior.prior.D16cut
    old17 := full.prior.prior.E17cut
    q11 := q11
    q12 := q12
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    image11 := out11
    image12 := out12
    image13 := out13
    image14 := out14
    image15 := out15
    image16 := out16
    link11 := link11
    link12 := link12
    link13 := link13
    link14 := link14
    link15 := link15
    link16 := link16
    link17 := link17
    T12image := T12image
    Y13image := Y13image
    R14image := R14image
    S15image := S15image
    T16image := T16image
    U17image := U17image
    Y13lower := Y13lower
    C15one := C15one
    E17zero := E17zero }

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z t p q s u v w x y z11 n r h U : Nat) (V13 : Fin 19)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 : Fin 2)
    (full : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17) :
    ActualProfile width rows base z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 := by
  have columns := profile_four_columns width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full
  refine { prior := full, four_columns := columns, four_target := ?_ }
  intro hfour
  obtain ⟨S11,T12,Y13,R14,S15,T16,U17,J11,J12,N13,N14,N15,N16,N17,col⟩ :=
    columns hfour
  refine ⟨col.C15one,col.E17zero,?_⟩
  have cropped : ((Q rows base 17).take 5).take 4=
      ([10,7,6,3+C15.val,U17] : List Nat).take 4 :=
    congrArg (fun xs : List Nat => xs.take 4) col.q17
  simpa only [List.take_take,col.C15one] using cropped

theorem caps_phase2_eleven_nine_low_eight_fifteen_four_profile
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
    Terminal2ElevenNineLowEightFifteenLow13Sixth.caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile
      width rows hc base hb entry return5 eight fifteen
  have joined := profile_refined width rows hc base hb z t p q s u v w x y z11 n r h U V13 b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 L5 L6 L7 L8 L9 L10 L11 M2 M3 M4 M12 K13 A13 B14 C15 D16 E17 full
  exact ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,joined⟩

theorem caps_phase2_eleven_nine_low_eight_fifteen_four_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8)
    (fifteen : (Q rows base 5).getD 5 0=15)
    (four : (Q rows base 13).getD 4 0=4) :
    highCarryAt (Q rows base 15) (scalarCarry (base+15)) 5=1 ∧
    highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4=0 ∧
    (Q rows base 17).take 4=[10,7,6,4] := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,s,u,v,w,x,y,z11,n,r,h,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,F6,G7,H8,I9,J10,K2,K3,K4,L5,L6,L7,L8,L9,L10,L11,M2,M3,M4,U,M12,K13,V13,A13,B14,C15,D16,E17,full⟩ :=
    caps_phase2_eleven_nine_low_eight_fifteen_four_profile
      width rows hc base hb entry return5 eight fifteen
  have hfour : V13.val=4 := full.prior.prior.prior.V13value.trans four
  have target := full.four_target hfour
  simpa only [full.prior.prior.prior.C15cut,full.prior.prior.prior.E17cut] using target

#print axioms profile_four_columns
#print axioms profile_refined
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_four_profile
#print axioms caps_phase2_eleven_nine_low_eight_fifteen_four_return
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenFour

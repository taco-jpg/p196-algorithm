import P196.W20ScalarT240.Terminal2ElevenNineLowEightSeventhAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineLowEightFutureActual
import P196.W20ScalarT240.Terminal5TenSixEightWidthActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightSeventh
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2ElevenNineLowSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenNineFifthTakeValue
private abbrev take_succ_getD := p196TwoElevenNineFifthTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

/-- The complete old34-witness profile and the SAME six R8 witnesses are
retained. K2/K3/K4 are the separate actual2/3/4 cut7 inlets. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base z t p q : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowEightFuture.FutureProfile width rows base z t
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4
  eight : (Q rows base 5).getD 4 0=8
  late : Terminal5TenSixEightSixth.ActualProfile width rows base q
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E5 F6 G7 H8 I9 J10
  width_seven : 7≤width
  pval : p=(Q rows base 2).getD 6 0
  p_bound : p≤18
  source_seven : (Q rows base 2).take 7=[3,9,11,9,z,t,p]
  K2cut : K2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7
  K3cut : K3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7
  K4cut : K4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7
  old2_link : E2.val=(p+K2.val)/10
  old3_link : E3.val=(r3 t p E2.val+K3.val)/10
  old4_link : E4.val=(v4 (x3 z t E2.val) (r3 t p E2.val) K3.val+K4.val)/10
  old_port : EightPort z t E3.val (x3 z t E2.val)
    (y4 (x3 z t E2.val) E3.val) (2*z+A3.val)
  image2 : (Q rows base 3).take 7=
    (step 2 ((Q rows base 2).take 7) K2.val).take 7
  image3 : (Q rows base 4).take 7=
    (step 3 ((Q rows base 3).take 7) K3.val).take 7
  image4 : (Q rows base 5).take 6=
    (step 4 ((Q rows base 4).take 7) K4.val).take 6
  q3 : (Q rows base 3).take 7=[9,13,1,1,z+10,x3 z t E2.val,r3 t p E2.val]
  q4 : (Q rows base 4).take 7=
    [0,7,3,3,2*z+A3.val,y4 (x3 z t E2.val) E3.val,
      v4 (x3 z t E2.val) (r3 t p E2.val) K3.val]
  q5 : (Q rows base 5).take 6=
    [7,10,6,5,8,u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
      (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val]
  future_value : q=u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
    (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val
  selected : SevenPort z t p E2.val E3.val E4.val K2.val K3.val K4.val
    (r3 t p E2.val) (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) q

theorem profile_eight_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2)
    (old : Terminal2ElevenNineLowEightFuture.FutureProfile width rows base z t
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E2 E3 E4)
    (eight : (Q rows base 5).getD 4 0=8) :
    ∃ p q : Nat, ∃ E5 F6 G7 H8 I9 J10 K2 K3 K4 : Fin 2,
      ActualProfile width rows base z t p q
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
          l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 := by
  obtain ⟨q,E5,F6,G7,H8,I9,J10,later⟩ := old.eight_future eight
  have hw7 : 7≤width :=
    Terminal5TenSixEightWidth.profile_width_seven width rows hc base hb q
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E5 F6 G7 H8 I9 J10 later
  have sourceLow := old.prior.old_source
  have zcases : z=1 ∨ z=5 := by omega
  have kcases : 2*z+A3.val=2 ∨ 2*z+A3.val=11 := by
    rcases sourceLow with h | h <;> omega
  have eight_formula :
      r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val=8 :=
    (take_value _ _ 5 4 (by decide) old.prior.q5).symm.trans eight
  have oldPort := old_eight_port z t E2.val A2.val A3.val E3.val A4.val
    (x3 z t E2.val) (y4 (x3 z t E2.val) E3.val)
    (r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val) l5.val
      old.prior.selected eight_formula
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let p := (Q rows base 2).getD 6 0
  have raw2 : (Q rows base 2).take 7=[3,9,11,9,z,t,p] := by
    calc
      _ = (Q rows base 2).take 6++[p] :=
        take_succ_getD _ 6 (by rw [len2]; omega)
      _ = [3,9,11,9,z,t,p] := by rw [old.prior.source_six]; rfl
  have pb : p≤18 := ports2.2.2.1 p
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨K2,K2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 7 (by decide) hw7 7 (by decide)
  change K2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7 at K2cut
  change (Q rows base 3).take 7=
    (step 2 ((Q rows base 2).take 7) K2.val).take 7 at out2
  have K2b : K2.val≤1 := Nat.le_of_lt_succ K2.isLt
  have E2b : E2.val≤1 := Nat.le_of_lt_succ E2.isLt
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 6
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6=
    ((Q rows base 2).getD 6 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7)/10 at rec2
  rw [←old.prior.E2cut,←K2cut] at rec2
  have link2 : E2.val=(p+K2.val)/10 := rec2
  have q3 : (Q rows base 3).take 7=
      [9,13,1,1,z+10,x3 z t E2.val,r3 t p E2.val] := by
    simpa only [raw2,image2_seven z t p E2.val K2.val
      zcases old.prior.t_bound E2b link2.symm] using out2
  obtain ⟨K3,K3cut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 7 (by decide) hw7 7 (by decide)
  change K3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7 at K3cut
  change (Q rows base 4).take 7=
    (step 3 ((Q rows base 3).take 7) K3.val).take 7 at out3
  have K3b : K3.val≤1 := Nat.le_of_lt_succ K3.isLt
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 6
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6=
    ((Q rows base 3).getD 6 0+highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7)/10 at rec3
  rw [←old.prior.E3cut,take_value _ _ 7 6 (by decide) q3,←K3cut] at rec3
  have link3 : E3.val=(r3 t p E2.val+K3.val)/10 := rec3
  have q4 : (Q rows base 4).take 7=
      [0,7,3,3,2*z+A3.val,y4 (x3 z t E2.val) E3.val,
        v4 (x3 z t E2.val) (r3 t p E2.val) K3.val] := by
    simpa only [q3,image3_seven z (x3 z t E2.val) (r3 t p E2.val)
      A3.val E3.val K3.val zcases (Nat.le_of_lt_succ A3.isLt)
        old.prior.old3_link.symm link3.symm] using out3
  obtain ⟨K4,K4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 7 (by decide) hw7 6 (by decide)
  change K4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7 at K4cut
  change (Q rows base 5).take 6=
    (step 4 ((Q rows base 4).take 7) K4.val).take 6 at out4
  have K4b : K4.val≤1 := Nat.le_of_lt_succ K4.isLt
  have E4b : E4.val≤1 := Nat.le_of_lt_succ E4.isLt
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 6
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6=
    ((Q rows base 4).getD 6 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7)/10 at rec4
  rw [←old.prior.E4cut,take_value _ _ 7 6 (by decide) q4,←K4cut] at rec4
  have link4 : E4.val=(v4 (x3 z t E2.val) (r3 t p E2.val) K3.val+K4.val)/10 := rec4
  have q5raw : (Q rows base 5).take 6=
      [7,10,6,5,r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val,
        u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
          (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val] := by
    simpa only [q4,image4_seven (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
      (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val K4.val
        kcases (y4_bound _ _) E4b link4.symm] using out4
  have q5 : (Q rows base 5).take 6=
      [7,10,6,5,8,u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
        (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val] := by
    simpa only [eight_formula] using q5raw
  have qval : q=u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
      (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val :=
    later.tval.trans (take_value _ _ 6 5 (by decide) q5)
  have qcases : q=10 ∨ q=15 := by
    rcases later.selected.1 with h | h <;> omega
  have future : u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
      (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val=10 ∨
      u5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val)
        (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) E4.val=15 := by
    rw [←qval]
    exact qcases
  have picked := selected z t p E2.val E3.val E4.val K2.val K3.val K4.val
    (x3 z t E2.val) (y4 (x3 z t E2.val) E3.val) (2*z+A3.val)
      oldPort pb E2b E4b K2b K3b K4b link2.symm link3.symm link4.symm future
  have pickedQ : SevenPort z t p E2.val E3.val E4.val K2.val K3.val K4.val
      (r3 t p E2.val) (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) q := by
    simpa only [←qval] using picked
  refine ⟨p,q,E5,F6,G7,H8,I9,J10,K2,K3,K4,?_⟩
  exact {
    prior := old
    eight := eight
    late := later
    width_seven := hw7
    pval := rfl
    p_bound := pb
    source_seven := raw2
    K2cut := K2cut
    K3cut := K3cut
    K4cut := K4cut
    old2_link := link2
    old3_link := link3
    old4_link := link4
    old_port := oldPort
    image2 := out2
    image3 := out3
    image4 := out4
    q3 := q3
    q4 := q4
    q5 := q5
    future_value := qval
    selected := pickedQ }

/-- Width7 would make the SAME phase2 seventh coefficient14,2,8 at the
three bases. The first two are absent from SevenPort; the third forces
phase3 seventh9, whereas its scalar tail is16. -/
theorem profile_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t p q : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 : Fin 2)
    (old : ActualProfile width rows base z t p q
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4) :
    8≤width := by
  by_cases wide : 8≤width
  · exact wide
  · have seven : width=7 := by
      have lower := old.width_seven
      omega
    exfalso
    have tail2 := caps_scalar_tail width rows hc (base+2) (by omega)
    have tail3 := caps_scalar_tail width rows hc (base+3) (by omega)
    rw [seven] at tail2 tail3
    change (Q rows base 2).getD 6 0=scalar (base+2) at tail2
    change (Q rows base 3).getD 6 0=scalar (base+3) at tail3
    have source2 : p=scalar (base+2) := old.pval.trans tail2
    have value3 : (Q rows base 3).getD 6 0=r3 t p E2.val :=
      take_value _ _ 7 6 (by decide) old.q3
    have source3 : r3 t p E2.val=scalar (base+3) := value3.symm.trans tail3
    have values := (port_values z t p E2.val E3.val E4.val K2.val K3.val K4.val
      (r3 t p E2.val) (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) q old.selected).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    rcases hb with rfl | rfl | rfl
    · have fourteen : p=14 := by simpa only [scalar] using source2
      omega
    · have two : p=2 := by simpa only [scalar] using source2
      omega
    · have eight : p=8 := by simpa only [scalar] using source2
      have nine := port_at_eight z t p E2.val E3.val E4.val K2.val K3.val K4.val
        (r3 t p E2.val) (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) q old.selected eight
      have sixteen : r3 t p E2.val=16 := by simpa only [scalar] using source3
      omega

theorem caps_phase2_eleven_nine_low_eight_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    ∃ b c d B C D : Fin 2, ∃ z t p q : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 : Fin 2,
      ActualProfile width rows base z t p q
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
          l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 ∧ 8≤width := by
  obtain ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,old⟩ :=
    Terminal2ElevenNineLowEightFuture.caps_phase2_eleven_nine_low_eight_future_profile
      width rows hc base hb entry return5
  obtain ⟨p,q,E5,F6,G7,H8,I9,J10,K2,K3,K4,profile⟩ :=
    profile_eight_seventh width rows hc base hb z t
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E2 E3 E4 old eight
  have hw8 := profile_width_eight width rows hc base hb z t p q
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 F6 G7 H8 I9 J10 K2 K3 K4 profile
  exact ⟨b,c,d,B,C,D,z,t,p,q,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,
    E5,F6,G7,H8,I9,J10,K2,K3,K4,profile,hw8⟩

theorem caps_phase2_eleven_nine_low_eight_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5])
    (eight : (Q rows base 5).getD 4 0=8) :
    8≤width ∧ (Q rows base 2).getD 6 0∈[0,3,4,7,8,9,12,13,16,17,18] ∧
    (Q rows base 5).getD 5 0∈[10,15] ∧
    (((Q rows base 2).getD 5 0=1 ∨ (Q rows base 2).getD 5 0=10) →
      (Q rows base 5).getD 5 0=15) ∧
    SevenPort ((Q rows base 2).getD 4 0) ((Q rows base 2).getD 5 0)
      ((Q rows base 2).getD 6 0)
      (highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6)
      (highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7)
      ((Q rows base 3).getD 6 0) ((Q rows base 4).getD 6 0)
      ((Q rows base 5).getD 5 0) := by
  obtain ⟨b,c,d,B,C,D,z,t,p,q,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,
    E5,F6,G7,H8,I9,J10,K2,K3,K4,profile,hw8⟩ :=
    caps_phase2_eleven_nine_low_eight_seventh_profile width rows hc base hb entry return5 eight
  have zvalue : (Q rows base 2).getD 4 0=z :=
    take_value _ _ 7 4 (by decide) profile.source_seven
  have tvalue : (Q rows base 2).getD 5 0=t :=
    take_value _ _ 7 5 (by decide) profile.source_seven
  have rvalue : (Q rows base 3).getD 6 0=r3 t p E2.val :=
    take_value _ _ 7 6 (by decide) profile.q3
  have vvalue : (Q rows base 4).getD 6 0=
      v4 (x3 z t E2.val) (r3 t p E2.val) K3.val :=
    take_value _ _ 7 6 (by decide) profile.q4
  have values := port_values z t p E2.val E3.val E4.val K2.val K3.val K4.val
    (r3 t p E2.val) (v4 (x3 z t E2.val) (r3 t p E2.val) K3.val) q profile.selected
  rw [zvalue,tvalue,←profile.pval,←profile.late.tval,
    ←profile.prior.prior.E2cut,←profile.prior.prior.E3cut,←profile.prior.prior.E4cut,
    ←profile.K2cut,←profile.K3cut,←profile.K4cut,rvalue,vvalue]
  exact ⟨hw8,values.1,values.2.1,values.2.2,profile.selected⟩

#print axioms profile_eight_seventh
#print axioms profile_width_eight
#print axioms caps_phase2_eleven_nine_low_eight_seventh_profile
#print axioms caps_phase2_eleven_nine_low_eight_seventh_values
end W20ScalarT240.Terminal2ElevenNineLowEightSeventh

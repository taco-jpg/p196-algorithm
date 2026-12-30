import P196.W20ScalarT240.Terminal2ElevenNineLowSixthAlgebra
import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSixthActual

namespace W20ScalarT240.Terminal2ElevenNineLowSixth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenNineFifthTakeValue
private abbrev take_succ_getD := p196TwoElevenNineFifthTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

/-- The complete old25-witness history and the six low-return witnesses stay
retained. E2/E3/E4 are separate actual cut6s; no equality of inlets is assumed. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2) : Prop where
  prior : Terminal2ElevenSixFuture.NineProfile width rows base z
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
  low : A7.val=0
  low_fifth : Terminal5TenSixLowFifth.ActualProfile width rows base
    ((Q rows base 5).getD 4 0)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
  width_six : 6≤width
  tval : t=(Q rows base 2).getD 5 0
  t_bound : t≤18
  source_six : (Q rows base 2).take 6=[3,9,11,9,z,t]
  E2cut : E2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6
  E3cut : E3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6
  E4cut : E4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6
  old2_link : A2.val=(t+E2.val)/10
  old3_link : A3.val=(x3 z t E2.val+E3.val)/10
  old4_link : A4.val=(y4 (x3 z t E2.val) E3.val+E4.val)/10
  old_source : (z=1 ∧ A3.val=0) ∨ (z=5 ∧ A3.val=1)
  image2 : (Q rows base 3).take 6=
    (step 2 ((Q rows base 2).take 6) E2.val).take 6
  image3 : (Q rows base 4).take 6=
    (step 3 ((Q rows base 3).take 6) E3.val).take 6
  image4 : (Q rows base 5).take 5=
    (step 4 ((Q rows base 4).take 6) E4.val).take 5
  q3 : (Q rows base 3).take 6=[9,13,1,1,z+10,x3 z t E2.val]
  q4 : (Q rows base 4).take 6=[0,7,3,3,2*z+A3.val,y4 (x3 z t E2.val) E3.val]
  q5 : (Q rows base 5).take 5=
    [7,10,6,5,r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val]
  selected : Port z t E2.val A2.val A3.val E3.val A4.val
    (x3 z t E2.val) (y4 (x3 z t E2.val) E3.val)
    (r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val) l5.val

theorem profile_low_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal2ElevenSixFuture.NineProfile width rows base z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10)
    (low : A7.val=0) :
    ∃ t : Nat, ∃ l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2,
      ActualProfile width rows base z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  have w5 : Terminal2ElevenSixFuture.nine_w z A3.val A4.val=5 :=
    ((Terminal5TenSixFuture.port_values _ _ _ _ old.future.selected).2.1 low).1
  have sameFuture : Terminal5TenSixFuture.FutureProfile width rows base 5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
    simpa only [w5] using old.future
  obtain ⟨l5,l6,l7,l8,l9,l10,later⟩ :=
    Terminal5TenSixLowFifth.profile_low_fifth width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 sameFuture low
  have hw6 : 6≤width :=
    Terminal2ElevenFourThirteenLowSixth.profile_low_width_six width rows hc base hb
      ((Q rows base 5).getD 4 0) p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 later
  have sourceLow := old.five_source low
  have zcases : z=1 ∨ z=5 := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let t := (Q rows base 2).getD 5 0
  have raw2 : (Q rows base 2).take 6=[3,9,11,9,z,t] := by
    calc
      _ = (Q rows base 2).take 5++[t] :=
        take_succ_getD _ 5 (by rw [len2]; omega)
      _ = [3,9,11,9,z,t] := by rw [old.prior.source_five]; rfl
  have tb : t≤18 := ports2.2.2.1 t
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨E2,E2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 6 (by decide) hw6 6 (by decide)
  change E2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6 at E2cut
  change (Q rows base 3).take 6=
    (step 2 ((Q rows base 2).take 6) E2.val).take 6 at out2
  have E2b : E2.val≤1 := Nat.le_of_lt_succ E2.isLt
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 5
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5=
    ((Q rows base 2).getD 5 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6)/10 at rec2
  rw [←old.prior.A2cut,←E2cut] at rec2
  have link2 : A2.val=(t+E2.val)/10 := rec2
  have q3 : (Q rows base 3).take 6=[9,13,1,1,z+10,x3 z t E2.val] := by
    simpa only [raw2,image2_six z t E2.val zcases tb E2b] using out2
  obtain ⟨E3,E3cut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 6 (by decide) hw6 6 (by decide)
  change E3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6 at E3cut
  change (Q rows base 4).take 6=
    (step 3 ((Q rows base 3).take 6) E3.val).take 6 at out3
  have E3b : E3.val≤1 := Nat.le_of_lt_succ E3.isLt
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 5
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5=
    ((Q rows base 3).getD 5 0+highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6)/10 at rec3
  rw [←old.prior.A3cut,take_value _ _ 6 5 (by decide) q3,←E3cut] at rec3
  have link3 : A3.val=(x3 z t E2.val+E3.val)/10 := rec3
  have q4 : (Q rows base 4).take 6=
      [0,7,3,3,2*z+A3.val,y4 (x3 z t E2.val) E3.val] := by
    simpa only [q3,image3_six z (x3 z t E2.val) A3.val E3.val
      zcases (Nat.le_of_lt_succ A3.isLt) link3.symm] using out3
  have yb : y4 (x3 z t E2.val) E3.val≤18 := y4_bound _ _
  have kcases : 2*z+A3.val=2 ∨ 2*z+A3.val=11 := by
    rcases sourceLow with h | h <;> omega
  obtain ⟨E4,E4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 6 (by decide) hw6 5 (by decide)
  change E4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6 at E4cut
  change (Q rows base 5).take 5=
    (step 4 ((Q rows base 4).take 6) E4.val).take 5 at out4
  have E4b : E4.val≤1 := Nat.le_of_lt_succ E4.isLt
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 5
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5=
    ((Q rows base 4).getD 5 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6)/10 at rec4
  rw [←old.prior.A4cut,take_value _ _ 6 5 (by decide) q4,←E4cut] at rec4
  have link4 : A4.val=(y4 (x3 z t E2.val) E3.val+E4.val)/10 := rec4
  have q5 : (Q rows base 5).take 5=
      [7,10,6,5,r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val] := by
    simpa only [q4,image4_six (2*z+A3.val) _ E4.val kcases yb E4b] using out4
  have rval : (Q rows base 5).getD 4 0=
      r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val :=
    take_value _ _ 5 4 (by decide) q5
  have sourcePort : Terminal5TenSixLowFifth.SourcePort
      (r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val) l5.val := by
    simpa only [rval] using later.source_port
  have picked := selected z t E2.val A2.val A3.val E3.val A4.val E4.val l5.val
    sourceLow tb E2b E3b E4b link2 link3 link4 sourcePort
  refine ⟨t,l5,l6,l7,l8,l9,l10,E2,E3,E4,?_⟩
  exact {
    prior := old
    low := low
    low_fifth := later
    width_six := hw6
    tval := rfl
    t_bound := tb
    source_six := raw2
    E2cut := E2cut
    E3cut := E3cut
    E4cut := E4cut
    old2_link := link2
    old3_link := link3
    old4_link := link4
    old_source := sourceLow
    image2 := out2
    image3 := out3
    image4 := out4
    q3 := q3
    q4 := q4
    q5 := q5
    selected := picked }

theorem caps_phase2_eleven_nine_low_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5]) :
    ∃ b c d B C D : Fin 2, ∃ z t : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2,
      ActualProfile width rows base z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  obtain ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal2ElevenSixFuture.caps_phase2_eleven_nine_future_profile
      width rows hc base hb entry
  have low := Terminal2ElevenSixFuture.phase11_five_cut_zero
    rows base A7 old.future.six_row return5
  obtain ⟨t,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩ :=
    profile_low_sixth width rows hc base hb z b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 old low
  exact ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩

theorem caps_phase2_eleven_nine_low_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5]) :
    6≤width ∧ (Q rows base 2).getD 4 0∈[1,5] ∧
    (Q rows base 2).getD 5 0∈[1,4,5,6,7,9,10,13,14,15,16] ∧
    ((Q rows base 2).getD 4 0=1 → (Q rows base 2).getD 5 0∈[1,4,6,10,13,15]) ∧
    ((Q rows base 2).getD 4 0=5 → (Q rows base 2).getD 5 0∈[5,7,9,14,16]) ∧
    Port ((Q rows base 2).getD 4 0) ((Q rows base 2).getD 5 0)
      (highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6)
      (highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5)
      ((Q rows base 3).getD 5 0) ((Q rows base 4).getD 5 0)
      ((Q rows base 5).getD 4 0)
      (highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5) := by
  obtain ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩ :=
    caps_phase2_eleven_nine_low_sixth_profile width rows hc base hb entry return5
  have xvalue : (Q rows base 3).getD 5 0=x3 z t E2.val :=
    take_value _ _ 6 5 (by decide) profile.q3
  have yvalue : (Q rows base 4).getD 5 0=y4 (x3 z t E2.val) E3.val :=
    take_value _ _ 6 5 (by decide) profile.q4
  have rvalue : (Q rows base 5).getD 4 0=
      r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val :=
    take_value _ _ 5 4 (by decide) profile.q5
  have values := port_values z t E2.val A2.val A3.val E3.val A4.val
    (x3 z t E2.val) (y4 (x3 z t E2.val) E3.val)
    (r5 (2*z+A3.val) (y4 (x3 z t E2.val) E3.val) E4.val) l5.val profile.selected
  rw [←profile.prior.prior.zval,←profile.tval,
    ←profile.E2cut,←profile.prior.prior.A2cut,←profile.prior.prior.A3cut,
    ←profile.E3cut,←profile.prior.prior.A4cut,xvalue,yvalue,rvalue,
    ←profile.low_fifth.acut]
  exact ⟨profile.width_six,values.1,values.2.1,values.2.2.1,values.2.2.2.1,profile.selected⟩

#print axioms profile_low_sixth
#print axioms caps_phase2_eleven_nine_low_sixth_profile
#print axioms caps_phase2_eleven_nine_low_sixth_values
end W20ScalarT240.Terminal2ElevenNineLowSixth

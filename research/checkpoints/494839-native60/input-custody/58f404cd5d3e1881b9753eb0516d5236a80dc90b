import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSixthAlgebra
import P196.W20ScalarT240.Terminal2ElevenSixFutureActual
import P196.W20ScalarT240.Terminal5TenSixLowFifthActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowSixth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue
private abbrev take_succ_getD := p196TwoElevenFourThirteenTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

/-- The SAME phase5 low exit and retained good11 row rule out physical width5.
This helper adds no assumption on a sixth coefficient or a fresh inward bit. -/
theorem profile_low_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (y : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 : Fin 2)
    (old : Terminal5TenSixLowFifth.ActualProfile width rows base y
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10) :
    6≤width := by
  have hw5 : 5≤width := old.prior.width_five
  by_cases wide : 6≤width
  · exact wide
  have atFive : width=5 := by omega
  have yb : y≤8 := by
    rcases old.source_port with h | h <;> omega
  have low5 : lowCarryAt (Q rows base 5) (leftLow (base+5) (cut (base+5))) 5=0 := by
    change (norm ((Q rows base 5).take 5) (leftLow (base+5) (cut (base+5)))).2=0
    rw [old.entry]
    exact low_five_exit _ y (leftLow_le_one _ _) yb
  obtain ⟨j,r,a11,b12,c13,d14,good,jone,rvalues⟩ := old.good11
  have offset_two : Terminal11ZeroFiveFifth.offset j=2 := by
    simp [Terminal11ZeroFiveFifth.offset,jone]
  have q11 : (Q rows base 11).take 5=[1,7,5,2,r.val] := by
    simpa only [offset_two] using good.q11
  have rlow : 10≤r.val := by
    rcases rvalues with h | h <;> omega
  have rb : r.val≤18 := Nat.le_of_lt_succ r.isLt
  have low11 : lowCarryAt (Q rows base 11) (leftLow (base+11) (cut (base+11))) 5=1 := by
    change (norm ((Q rows base 11).take 5) (leftLow (base+11) (cut (base+11)))).2=1
    rw [q11]
    exact good_eleven_exit _ r.val (leftLow_le_one _ _) rlow rb
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have exit5 : lowCarryAt (Q rows base 5) (leftLow (base+5) (cut (base+5))) 5=
      scalarCarry (base+5) := by
    simpa only [atFive] using ports5.2.2.2.2.2.2.1
  have exit11 : lowCarryAt (Q rows base 11) (leftLow (base+11) (cut (base+11))) 5=
      scalarCarry (base+11) := by
    simpa only [atFive] using ports11.2.2.2.2.2.2.1
  rcases hb with h0 | h80 | h160
  · have sc : scalarCarry (base+11)=0 := by rw [h0]; rfl
    have bad : (1 : Nat)=0 := low11.symm.trans (exit11.trans sc)
    omega
  · have sc : scalarCarry (base+5)=1 := by rw [h80]; rfl
    have bad : (0 : Nat)=1 := low5.symm.trans (exit5.trans sc)
    omega
  · have sc : scalarCarry (base+5)=1 := by rw [h160]; rfl
    have bad : (0 : Nat)=1 := low5.symm.trans (exit5.trans sc)
    omega

/-- Every old witness remains, including the full five/six return profile.
l5..l10 belong to RootLowFifth; E2/E3/E4 are separate actual cut6s. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base p z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2) : Prop where
  prior : Terminal2ElevenSixFuture.FourThirteenProfile width rows base p z
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
  low : A7.val=0
  low_fifth : Terminal5TenSixLowFifth.ActualProfile width rows base
    ((Q rows base 5).getD 4 0)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
  width_six : 6≤width
  tval : t=(Q rows base 2).getD 5 0
  t_bound : t≤18
  source_six : (Q rows base 2).take 6=[3,9,11,p,z,t]
  E2cut : E2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6
  E3cut : E3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6
  E4cut : E4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6
  old2_link : A2.val=(t+E2.val)/10
  old3_link : A3.val=(x3 z t E2.val+E3.val)/10
  old4_link : A4.val=(y4 (x3 z t E2.val) E3.val+E4.val)/10
  middle_one : A3.val=1
  image2 : (Q rows base 3).take 6=
    (step 2 ((Q rows base 2).take 6) E2.val).take 6
  image3 : (Q rows base 4).take 6=
    (step 3 ((Q rows base 3).take 6) E3.val).take 6
  image4 : (Q rows base 5).take 5=
    (step 4 ((Q rows base 4).take 6) E4.val).take 5
  q3 : (Q rows base 3).take 6=[9,13,1,6,5,x3 z t E2.val]
  q4 : (Q rows base 4).take 6=[0,7,3,12,11,y4 (x3 z t E2.val) E3.val]
  q5 : (Q rows base 5).take 5=[7,10,6,5,r5 (y4 (x3 z t E2.val) E3.val) E4.val]
  selected : z=1 ∧ t=9 ∧ A2.val=1 ∧ E2.val=1 ∧
    E3.val=0 ∧ A4.val=0 ∧ l5.val=0
  literal_rows : (Q rows base 3).take 6=[9,13,1,6,5,11] ∧
    (Q rows base 4).take 6=[0,7,3,12,11,2] ∧
    (Q rows base 5).take 5=[7,10,6,5,4]

theorem profile_low_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (p z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal2ElevenSixFuture.FourThirteenProfile width rows base p z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10)
    (low : A7.val=0) :
    ∃ t : Nat, ∃ l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2,
      ActualProfile width rows base p z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  have w5 : Terminal2ElevenSixFuture.four_thirteen_w p z A2.val A3.val A4.val=5 :=
    ((Terminal5TenSixFuture.port_values _ _ _ _ old.future.selected).2.1 low).1
  have sameFuture : Terminal5TenSixFuture.FutureProfile width rows base 5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
    simpa only [w5] using old.future
  obtain ⟨l5,l6,l7,l8,l9,l10,later⟩ :=
    Terminal5TenSixLowFifth.profile_low_fifth width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 sameFuture low
  have hw6 : 6≤width := profile_low_width_six width rows hc base hb
    ((Q rows base 5).getD 4 0) p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 later
  have sourceLow := old.five_source low
  have zcases : z=1 ∨ z=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using sourceLow.1
  have A3one : A3.val=1 := sourceLow.2
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let t := (Q rows base 2).getD 5 0
  have raw2 : (Q rows base 2).take 6=[3,9,11,p,z,t] := by
    calc
      _ = (Q rows base 2).take 5++[t] :=
        take_succ_getD _ 5 (by rw [len2]; omega)
      _ = [3,9,11,p,z,t] := by rw [old.prior.source_five]; rfl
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
  have q3 : (Q rows base 3).take 6=[9,13,1,6,5,x3 z t E2.val] := by
    simpa only [raw2,image2_six p z t E2.val old.prior.source_choices zcases tb E2b] using out2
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
  have gate3 : (x3 z t E2.val+E3.val)/10=1 := link3.symm.trans A3one
  have q4 : (Q rows base 4).take 6=[0,7,3,12,11,y4 (x3 z t E2.val) E3.val] := by
    simpa only [q3,image3_six _ E3.val gate3] using out3
  have yb : y4 (x3 z t E2.val) E3.val≤18 := by
    unfold y4
    omega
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
  have q5 : (Q rows base 5).take 5=[7,10,6,5,r5 (y4 (x3 z t E2.val) E3.val) E4.val] := by
    simpa only [q4,image4_six _ E4.val yb E4b] using out4
  have rval : (Q rows base 5).getD 4 0=r5 (y4 (x3 z t E2.val) E3.val) E4.val :=
    take_value _ _ 5 4 (by decide) q5
  have values : r5 (y4 (x3 z t E2.val) E3.val) E4.val=4 ∨
      r5 (y4 (x3 z t E2.val) E3.val) E4.val=8 := by
    have port := later.source_port
    unfold Terminal5TenSixLowFifth.SourcePort at port
    rw [rval] at port
    omega
  obtain ⟨z1,t9,E2one,E3zero,x11,y2,r4,cut2one,cut4zero⟩ :=
    source_selected z t E2.val E3.val E4.val zcases tb E2b E3b E4b gate3 values
  have l5zero : l5.val=0 := by
    have port := later.source_port
    unfold Terminal5TenSixLowFifth.SourcePort at port
    rw [rval,r4] at port
    omega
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
    middle_one := A3one
    image2 := out2
    image3 := out3
    image4 := out4
    q3 := q3
    q4 := q4
    q5 := q5
    selected := ⟨z1,t9,link2.trans cut2one,E2one,E3zero,link4.trans cut4zero,l5zero⟩
    literal_rows := ⟨by simpa only [x11] using q3,
      by simpa only [y2] using q4,
      by simpa only [r4] using q5⟩ }

theorem caps_phase2_eleven_four_thirteen_low_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (return5 : (Q rows base 11).take 3=[1,7,5]) :
    ∃ b c d B C D : Fin 2, ∃ z t : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2,
      ActualProfile width rows base p z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  obtain ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal2ElevenSixFuture.caps_phase2_eleven_four_thirteen_future_profile
      width rows hc base hb p hp entry
  have low := Terminal2ElevenSixFuture.phase11_five_cut_zero
    rows base A7 old.future.six_row return5
  obtain ⟨t,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩ :=
    profile_low_sixth width rows hc base hb p z b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 old low
  exact ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩

theorem caps_phase2_eleven_four_thirteen_low_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (return5 : (Q rows base 11).take 3=[1,7,5]) :
    6≤width ∧ (Q rows base 2).take 6=[3,9,11,p,1,9] ∧
    highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5=1 ∧
    highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6=1 ∧
    highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6=0 ∧
    highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5=0 ∧
    (Q rows base 3).take 6=[9,13,1,6,5,11] ∧
    (Q rows base 4).take 6=[0,7,3,12,11,2] ∧
    (Q rows base 5).take 5=[7,10,6,5,4] ∧
    highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5=0 := by
  obtain ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,profile⟩ :=
    caps_phase2_eleven_four_thirteen_low_sixth_profile width rows hc base hb p hp entry return5
  rcases profile.selected with ⟨z1,t9,A2one,E2one,E3zero,A4zero,l5zero⟩
  exact ⟨profile.width_six,by simpa only [z1,t9] using profile.source_six,
    profile.prior.prior.A2cut.symm.trans A2one,
    profile.E2cut.symm.trans E2one,profile.E3cut.symm.trans E3zero,
    profile.prior.prior.A4cut.symm.trans A4zero,
    profile.literal_rows.1,profile.literal_rows.2.1,profile.literal_rows.2.2,
    profile.low_fifth.acut.symm.trans l5zero⟩

#print axioms profile_low_width_six
#print axioms profile_low_sixth
#print axioms caps_phase2_eleven_four_thirteen_low_sixth_profile
#print axioms caps_phase2_eleven_four_thirteen_low_sixth_values
end W20ScalarT240.Terminal2ElevenFourThirteenLowSixth

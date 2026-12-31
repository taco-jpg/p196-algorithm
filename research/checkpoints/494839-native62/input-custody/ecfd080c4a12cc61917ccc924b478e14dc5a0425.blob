import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSeventhAlgebra
import P196.W20ScalarT240.Terminal5TenSixFourLowSixthActual

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowSeventh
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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base p z t x u : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 : Fin 2) : Prop where
  prior : Terminal2ElevenFourThirteenLowSixth.ActualProfile width rows base p z t
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4
  later : Terminal5TenSixFourLowSixth.ActualProfile width rows base x
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E5 E6 E7 E8 E9 E10
  width_eight : 8≤width
  value : u=(Q rows base 2).getD 6 0
  bound : u≤18
  entry : (Q rows base 2).take 7=[3,9,11,p,1,9,u]
  F2cut : F2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7
  F3cut : F3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7
  F4cut : F4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7
  image2 : (Q rows base 3).take 7=(step 2 ((Q rows base 2).take 7) F2.val).take 7
  image3 : (Q rows base 4).take 7=(step 3 ((Q rows base 3).take 7) F3.val).take 7
  image4 : (Q rows base 5).take 6=(step 4 ((Q rows base 4).take 7) F4.val).take 6
  gates : Gates p u F2.val F3.val F4.val
  selected : Selection p u F2.val F3.val F4.val
  source_port : SourcePort u F3.val
  cut4_link : E4.val=F3.val
  forced_later : x=5 ∧ E5.val=0 ∧ l6.val=1
  q3 : (Q rows base 3).take 7=[9,13,1,6,5,11,if u=11 then 1 else 5]
  q4 : (Q rows base 4).take 7=[0,7,3,12,11,2,if u=11 then 3 else 12]
  q5 : (Q rows base 5).take 6=[7,10,6,5,4,5]

theorem profile_low_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (p z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2)
    (old : Terminal2ElevenFourThirteenLowSixth.ActualProfile width rows base p z t
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4) :
    ∃ x u : Nat, ∃ E5 E6 E7 E8 E9 E10 F2 F3 F4 : Fin 2,
      ActualProfile width rows base p z t x u b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 := by
  have y4 : (Q rows base 5).getD 4 0=4 :=
    take_value _ _ 5 4 (by decide) old.literal_rows.2.2
  have low4 : Terminal5TenSixLowFifth.ActualProfile width rows base 4
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 := by
    simpa only [y4] using old.low_fifth
  obtain ⟨x,E5,E6,E7,E8,E9,E10,later⟩ :=
    Terminal5TenSixFourLowSixth.profile_four_low_sixth
      width rows hc base hb p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 low4
  have hw7 : 7≤width := later.width_seven
  have hp : p=4 ∨ p=13 := old.prior.prior.source_choices
  obtain ⟨z1,t9,_A2one,E2one,E3zero,_A4zero,_l5zero⟩ := old.selected
  have source6 : (Q rows base 2).take 6=[3,9,11,p,1,9] := by
    simpa only [z1,t9] using old.source_six
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let u := (Q rows base 2).getD 6 0
  have entry : (Q rows base 2).take 7=[3,9,11,p,1,9,u] := by
    calc
      _ = (Q rows base 2).take 6++[u] :=
        take_succ_getD _ 6 (by rw [len2]; omega)
      _ = [3,9,11,p,1,9,u] := by rw [source6]; rfl
  have ub : u≤18 := ports2.2.2.1 u
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨F2,F2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 7 (by decide) hw7 7 (by decide)
  change F2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7 at F2cut
  change (Q rows base 3).take 7=(step 2 ((Q rows base 2).take 7) F2.val).take 7 at out2
  have q3 : (Q rows base 3).take 7=row3 p u F2.val := by
    simpa only [entry,row3] using out2
  obtain ⟨F3,F3cut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 7 (by decide) hw7 7 (by decide)
  change F3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7 at F3cut
  change (Q rows base 4).take 7=(step 3 ((Q rows base 3).take 7) F3.val).take 7 at out3
  have q4 : (Q rows base 4).take 7=row4 p u F2.val F3.val := by
    simpa only [q3,row4] using out3
  obtain ⟨F4,F4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 7 (by decide) hw7 6 (by decide)
  change F4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7 at F4cut
  change (Q rows base 5).take 6=(step 4 ((Q rows base 4).take 7) F4.val).take 6 at out4
  have q5 : (Q rows base 5).take 6=row5 p u F2.val F3.val F4.val := by
    simpa only [q4,row5] using out4
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 6
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 6=
    (u+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7)/10 at rec2
  rw [←old.E2cut,←F2cut] at rec2
  have gate2 : (u+F2.val)/10=1 := rec2.symm.trans E2one
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 6
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 6=
    ((Q rows base 3).getD 6 0+highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7)/10 at rec3
  rw [take_value _ _ 7 6 (by decide) q3,←old.E3cut,←F3cut] at rec3
  have gate3 : ((row3 p u F2.val).getD 6 0+F3.val)/10=0 :=
    rec3.symm.trans E3zero
  have join : (row5 p u F2.val F3.val F4.val).getD 5 0=x :=
    (take_value _ _ 6 5 (by decide) q5).symm.trans later.value.symm
  have terminal : (row5 p u F2.val F3.val F4.val).getD 5 0=0 ∨
      (row5 p u F2.val F3.val F4.val).getD 5 0=5 := by
    rw [join]
    have port := later.source_port
    unfold Terminal5TenSixFourLowSixth.SourcePort at port
    omega
  have gates : Gates p u F2.val F3.val F4.val := ⟨gate2,gate3,terminal⟩
  have picked := selected p u hp ub F2 F3 F4 gates
  obtain ⟨port,R3,R4,R5,cut4⟩ := picked
  have literal5 : (Q rows base 5).take 6=[7,10,6,5,4,5] := q5.trans R5
  have x5 : x=5 := later.value.trans (take_value _ _ 6 5 (by decide) literal5)
  have E5zero : E5.val=0 := by
    have source := later.source_port
    unfold Terminal5TenSixFourLowSixth.SourcePort at source
    omega
  have l6one : l6.val=1 := later.old6_fibers.2 x5
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 6
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6=
    ((Q rows base 4).getD 6 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7)/10 at rec4
  rw [take_value _ _ 7 6 (by decide) q4,←old.E4cut,←F4cut] at rec4
  have link4 : E4.val=F3.val := rec4.trans cut4
  have hw8 : 8≤width := by
    by_cases wide : 8≤width
    · exact wide
    · have seven : width=7 := by omega
      have tail := caps_scalar_tail width rows hc (base+2) (by omega)
      have boundary : u=scalar (base+2) := by
        simpa only [tailDigit,seven] using tail
      exact False.elim (source_width_seven_impossible base u F3.val hb port boundary)
  refine ⟨x,u,E5,E6,E7,E8,E9,E10,F2,F3,F4,?_⟩
  exact {
    prior := old
    later := later
    width_eight := hw8
    value := rfl
    bound := ub
    entry := entry
    F2cut := F2cut
    F3cut := F3cut
    F4cut := F4cut
    image2 := out2
    image3 := out3
    image4 := out4
    gates := gates
    selected := ⟨port,R3,R4,R5,cut4⟩
    source_port := port
    cut4_link := link4
    forced_later := ⟨x5,E5zero,l6one⟩
    q3 := q3.trans R3
    q4 := q4.trans R4
    q5 := literal5 }

theorem caps_phase2_eleven_four_thirteen_low_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ z t x u : Nat, ∃ b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 : Fin 2,
      ActualProfile width rows base p z t x u b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 := by
  obtain ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,old⟩ :=
    Terminal2ElevenFourThirteenLowSixth.caps_phase2_eleven_four_thirteen_low_sixth_profile
      width rows hc base hb p hp entry five
  obtain ⟨x,u,E5,E6,E7,E8,E9,E10,F2,F3,F4,profile⟩ :=
    profile_low_seventh width rows hc base hb p z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 old
  exact ⟨z,t,x,u,b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,E6,E7,E8,E9,E10,F2,F3,F4,profile⟩

theorem caps_phase2_eleven_four_thirteen_low_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    8≤width ∧
    ((Q rows base 2).getD 6 0=11 ∨ (Q rows base 2).getD 6 0=15) ∧
    (Q rows base 2).take 6=[3,9,11,p,1,9] ∧
    (Q rows base 5).take 6=[7,10,6,5,4,5] ∧
    highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6=0 ∧
    (Q rows base 11).take 5=[1,7,5,2,11] ∧
    highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=1 ∧
    highCarryAt (Q rows base 4) (scalarCarry (base+4)) 6=
      highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7 := by
  obtain ⟨z,t,x,u,b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,E6,E7,E8,E9,E10,F2,F3,F4,profile⟩ :=
    caps_phase2_eleven_four_thirteen_low_seventh_profile
      width rows hc base hb p hp entry five
  have values : u=11 ∨ u=15 := by
    have port := profile.source_port
    unfold SourcePort at port
    omega
  obtain ⟨j,r,a11,b12,c13,d14,good,_j1,_r11,a11one⟩ := profile.later.good11
  have source6 : (Q rows base 2).take 6=[3,9,11,p,1,9] := by
    have h := congrArg (fun q : List Nat => q.take 6) profile.entry
    simpa only [List.take_take] using h
  refine ⟨profile.width_eight,?_,source6,profile.q5,
    profile.later.acut.symm.trans profile.forced_later.2.1,
    profile.later.q11,good.acut.symm.trans a11one,
    profile.prior.E4cut.symm.trans (profile.cut4_link.trans profile.F3cut)⟩
  simpa only [profile.value] using values

#print axioms profile_low_seventh
#print axioms caps_phase2_eleven_four_thirteen_low_seventh_profile
#print axioms caps_phase2_eleven_four_thirteen_low_seventh_values
end W20ScalarT240.Terminal2ElevenFourThirteenLowSeventh

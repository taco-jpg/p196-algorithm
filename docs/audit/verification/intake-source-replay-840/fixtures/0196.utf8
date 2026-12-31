import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowEighthAlgebra
import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSeventhActual
import P196.W20ScalarT240.Terminal5TenSixFourFiveSeventhActual

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowEighth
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

structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base p z t x u n : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 G2 G3 G4 : Fin 2) : Prop where
  prior : Terminal2ElevenFourThirteenLowSeventh.ActualProfile width rows base p z t x u
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4
  upper_history : ∃ v5 : Nat, ∃ J5 J6 J7 J8 J9 J10 : Fin 2,
    Terminal5TenSixFourFiveSeventh.ActualProfile width rows base v5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
      E5 E6 E7 E8 E9 E10 J5 J6 J7 J8 J9 J10
  width_nine : 9≤width
  value : n=(Q rows base 2).getD 7 0
  bound : n≤18
  entry : (Q rows base 2).take 8=[3,9,11,p,1,9,u,n]
  G2cut : G2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8
  G3cut : G3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8
  G4cut : G4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8
  link2 : F2.val=(n+G2.val)/10
  link3 : F3.val=((row3 p u n G2.val).getD 7 0+G3.val)/10
  link4 : F4.val=((row4 p u n G2.val G3.val).getD 7 0+G4.val)/10
  image2 : (Q rows base 3).take 8=
    (step 2 ((Q rows base 2).take 8) G2.val).take 8
  image3 : (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) G3.val).take 8
  image4 : (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) G4.val).take 7
  q3 : (Q rows base 3).take 8=row3 p u n G2.val
  q4 : (Q rows base 4).take 8=row4 p u n G2.val G3.val
  q5 : (Q rows base 5).take 7=row5 p u n G2.val G3.val G4.val
  gates : Gates p u n G2.val G3.val G4.val
  selected : SourcePort u n ∧
    2≤(row5 p u n G2.val G3.val G4.val).getD 6 0 ∧
    (row5 p u n G2.val G3.val G4.val).getD 6 0≤8
  source_port : SourcePort u n
  phase5_seventh_bounds : 2≤(Q rows base 5).getD 6 0 ∧
    (Q rows base 5).getD 6 0≤8

theorem profile_low_eighth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (p z t x u : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 : Fin 2)
    (old : Terminal2ElevenFourThirteenLowSeventh.ActualProfile width rows base p z t x u
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4) :
    ∃ n : Nat, ∃ G2 G3 G4 : Fin 2,
      ActualProfile width rows base p z t x u n b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 G2 G3 G4 := by
  have hw8 : 8≤width := old.width_eight
  have x5 : x=5 := old.forced_later.1
  have later5 : Terminal5TenSixFourLowSixth.ActualProfile width rows base 5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
      E5 E6 E7 E8 E9 E10 := by
    simpa only [x5] using old.later
  obtain ⟨v5,J5,J6,J7,J8,J9,J10,upper_history⟩ :=
    Terminal5TenSixFourFiveSeventh.profile_four_five_seventh width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
      E5 E6 E7 E8 E9 E10 later5
  have hp : p=4 ∨ p=13 := old.prior.prior.prior.source_choices
  have hu : u=11 ∨ u=15 := by
    have port := old.source_port
    rcases port with ⟨eleven,_⟩ | ⟨fifteen,_⟩
    · exact Or.inl eleven
    · exact Or.inr fifteen
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let n := (Q rows base 2).getD 7 0
  have entry : (Q rows base 2).take 8=[3,9,11,p,1,9,u,n] := by
    calc
      _ = (Q rows base 2).take 7++[n] :=
        take_succ_getD _ 7 (by rw [len2]; omega)
      _ = [3,9,11,p,1,9,u,n] := by rw [old.entry]; rfl
  have nb : n≤18 := ports2.2.2.1 n
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨G2,G2cut,out2⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 2 (by decide) 8 (by decide) hw8 8 (by decide)
  change G2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8 at G2cut
  change (Q rows base 3).take 8=
    (step 2 ((Q rows base 2).take 8) G2.val).take 8 at out2
  have q3 : (Q rows base 3).take 8=row3 p u n G2.val := by
    simpa only [entry,row3] using out2
  obtain ⟨G3,G3cut,out3⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 3 (by decide) 8 (by decide) hw8 8 (by decide)
  change G3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8 at G3cut
  change (Q rows base 4).take 8=
    (step 3 ((Q rows base 3).take 8) G3.val).take 8 at out3
  have q4 : (Q rows base 4).take 8=row4 p u n G2.val G3.val := by
    simpa only [q3,row4] using out3
  obtain ⟨G4,G4cut,out4⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 4 (by decide) 8 (by decide) hw8 7 (by decide)
  change G4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8 at G4cut
  change (Q rows base 5).take 7=
    (step 4 ((Q rows base 4).take 8) G4.val).take 7 at out4
  have q5 : (Q rows base 5).take 7=row5 p u n G2.val G3.val G4.val := by
    simpa only [q4,row5] using out4
  have crop3 : (Q rows base 3).take 7=(row3 p u n G2.val).take 7 := by
    have cropped := congrArg (fun q : List Nat => q.take 7) q3
    simpa only [List.take_take] using cropped
  have crop4 : (Q rows base 4).take 7=(row4 p u n G2.val G3.val).take 7 := by
    have cropped := congrArg (fun q : List Nat => q.take 7) q4
    simpa only [List.take_take] using cropped
  have crop5 : (Q rows base 5).take 6=(row5 p u n G2.val G3.val G4.val).take 6 := by
    have cropped := congrArg (fun q : List Nat => q.take 6) q5
    simpa only [List.take_take] using cropped
  have gates : Gates p u n G2.val G3.val G4.val :=
    ⟨crop3.symm.trans old.q3,crop4.symm.trans old.q4,crop5.symm.trans old.q5⟩
  have last5 : (Q rows base 5).getD 6 0=
      (row5 p u n G2.val G3.val G4.val).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q5
  have actual_upper : (Q rows base 5).getD 6 0≤8 := by
    rw [←upper_history.value]
    exact upper_history.bound
  have upper : (row5 p u n G2.val G3.val G4.val).getD 6 0≤8 := by
    rw [←last5]
    exact actual_upper
  have picked := eighth_values p u n hp hu nb G2 G3 G4 gates upper
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 7
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 7=
    (n+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 8)/10 at rec2
  rw [←old.F2cut,←G2cut] at rec2
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 7
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 7=
    ((Q rows base 3).getD 7 0+highCarryAt (Q rows base 3) (scalarCarry (base+3)) 8)/10 at rec3
  rw [take_value _ _ 8 7 (by decide) q3,←old.F3cut,←G3cut] at rec3
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 7
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 7=
    ((Q rows base 4).getD 7 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 8)/10 at rec4
  rw [take_value _ _ 8 7 (by decide) q4,←old.F4cut,←G4cut] at rec4
  have seventh_bounds : 2≤(Q rows base 5).getD 6 0 ∧
      (Q rows base 5).getD 6 0≤8 := by
    rw [last5]
    exact picked.2
  have hw9 : 9≤width := by
    by_cases wide : 9≤width
    · exact wide
    · have width8 : width=8 := by omega
      have physical2 := caps_scalar_tail width rows hc (base+2) (by omega)
      have tail2 : n=scalar (base+2) := by
        simpa only [tailDigit,width8] using physical2
      have physical3 := caps_scalar_tail width rows hc (base+3) (by omega)
      have tail3actual : (Q rows base 3).getD 7 0=scalar (base+3) := by
        simpa only [tailDigit,width8] using physical3
      have last3 : (Q rows base 3).getD 7 0=(row3 p u n G2.val).getD 7 0 :=
        take_value _ _ 8 7 (by decide) q3
      have tail3 : (row3 p u n G2.val).getD 7 0=scalar (base+3) :=
        last3.symm.trans tail3actual
      exact False.elim (source_width_eight_impossible base p u n
        hb hp hu G2 G3 G4 gates upper tail2 tail3)
  refine ⟨n,G2,G3,G4,?_⟩
  exact {
    prior := old
    upper_history := ⟨v5,J5,J6,J7,J8,J9,J10,upper_history⟩
    width_nine := hw9
    value := rfl
    bound := nb
    entry := entry
    G2cut := G2cut
    G3cut := G3cut
    G4cut := G4cut
    link2 := rec2
    link3 := rec3
    link4 := rec4
    image2 := out2
    image3 := out3
    image4 := out4
    q3 := q3
    q4 := q4
    q5 := q5
    gates := gates
    selected := picked
    source_port := picked.1
    phase5_seventh_bounds := seventh_bounds }

theorem caps_phase2_eleven_four_thirteen_low_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ z t x u n : Nat, ∃ b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 G2 G3 G4 : Fin 2,
      ActualProfile width rows base p z t x u n b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 G2 G3 G4 := by
  obtain ⟨z,t,x,u,b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,E6,E7,E8,E9,E10,F2,F3,F4,old⟩ :=
    Terminal2ElevenFourThirteenLowSeventh.caps_phase2_eleven_four_thirteen_low_seventh_profile
      width rows hc base hb p hp entry five
  obtain ⟨n,G2,G3,G4,full⟩ :=
    profile_low_eighth width rows hc base hb p z t x u b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 E5 E6 E7 E8 E9 E10 F2 F3 F4 old
  exact ⟨z,t,x,u,n,b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,E6,E7,E8,E9,E10,F2,F3,F4,G2,G3,G4,full⟩

theorem caps_phase2_eleven_four_thirteen_low_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (Q rows base 2).take 4=[3,9,11,p])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    9≤width ∧
    SourcePort ((Q rows base 2).getD 6 0) ((Q rows base 2).getD 7 0) ∧
    2≤(Q rows base 5).getD 6 0 ∧ (Q rows base 5).getD 6 0≤8 := by
  obtain ⟨z,t,x,u,n,b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,E5,E6,E7,E8,E9,E10,F2,F3,F4,G2,G3,G4,full⟩ :=
    caps_phase2_eleven_four_thirteen_low_eighth_profile width rows hc base hb p hp entry five
  refine ⟨full.width_nine,?_,full.phase5_seventh_bounds.1,full.phase5_seventh_bounds.2⟩
  simpa only [full.prior.value,full.value] using full.source_port

#print axioms profile_low_eighth
#print axioms caps_phase2_eleven_four_thirteen_low_eighth_profile
#print axioms caps_phase2_eleven_four_thirteen_low_eighth_values
end W20ScalarT240.Terminal2ElevenFourThirteenLowEighth

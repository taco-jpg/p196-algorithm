import P196.W20ScalarT240.Terminal5TenSixFourFiveSeventhAlgebra
import P196.W20ScalarT240.Terminal5TenSixFourLowSixthActual
import P196.W20ScalarT240.Terminal11LowSixthActual
import P196.W20ScalarT240.Terminal13LowSevenNine
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal5TenSixFourFiveSeventh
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

theorem caps_phase6_nine_cut_sum
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (source : (Q rows base 5).take 7=[7,10,6,5,4,5,4])
    (image : (Q rows base 6).take 7=[15,0,13,10,8,10,9])
    (high5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=1) :
    highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7+
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1 := by
  have low5 : lowCarryAt (Q rows base 5) (leftLow (base+5) (cut (base+5))) 7=0 := by
    change (norm ((Q rows base 5).take 7) (leftLow (base+5) (cut (base+5)))).2=0
    rw [source]
    exact four_source_low_exit _ (leftLow_le_one _ _)
  have low6 : lowCarryAt (Q rows base 6) (leftLow (base+6) (cut (base+6))) 7=1 := by
    change (norm ((Q rows base 6).take 7) (leftLow (base+6) (cut (base+6)))).2=1
    rw [image]
    exact nine_image_low_exit _ (leftLow_le_one _ _)
  have ports6 := edge_ports width (base+6) _ _
    (actual_edge width rows hc (base+6) (by omega))
  have ports7 := edge_ports width (base+7) _ _
    (actual_edge width rows hc (base+7) (by omega))
  have bound6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7≤1 :=
    ports6.2.2.2.2.1 7
  have bound7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7≤1 :=
    ports7.2.2.2.2.1 7
  have value6 : (Q rows base 6).getD 6 0=9 := take_value _ _ 7 6 (by decide) image
  have digit := highDigitAt_eq (Q rows base 6) (scalarCarry (base+6)) 6
    (by rw [ports6.1]; omega)
  change highDigitAt (Q rows base 6) (scalarCarry (base+6)) 6=
    ((Q rows base 6).getD 6 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7)%10 at digit
  rw [value6] at digit
  have prev : base+6-1=base+5 := by omega
  have next5 : (base+5+1)%240=base+6 := by omega
  have next6 : (base+6+1)%240=base+7 := by omega
  have edge5 : edgeB width (base+6-1) (Q rows base 5) (Q rows base 6)=true := by
    simpa only [Q,prev,next5] using actual_edge width rows hc (base+5) (by omega)
  have edge6 : edgeB width (base+6) (Q rows base 6) (Q rows base 7)=true := by
    simpa only [Q,next6] using actual_edge width rows hc (base+6) (by omega)
  by_cases goal : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7+
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1
  · exact goal
  · have alternatives :
        (highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=0 ∧
          highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0) ∨
        (highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1 ∧
          highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) := by omega
    rcases alternatives with ⟨h6,h7⟩ | ⟨h6,h7⟩
    · have previous : highDigitAt (Q rows base 6) (scalarCarry (base+6)) (7-1)=9 := by
        simpa only [h6] using digit
      exact False.elim (ShiftedColumnDualTrap.shifted_no_dual_trap width (base+6)
        (Q rows base 5) (Q rows base 6) (Q rows base 7) edge5 edge6
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        7 (by decide) hw low6 h6
        (by simpa only [next6] using h7) previous)
    · have previous : highDigitAt (Q rows base 6) (scalarCarry (base+6)) (7-1)=0 := by
        simpa only [h6] using digit
      exact False.elim (Terminal13LowSevenNine.shifted_no_high_dead_end width (base+6)
        (Q rows base 5) (Q rows base 6) (Q rows base 7) edge5 edge6
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        7 (by decide) hw low5 high5 low6 h6
        (by simpa only [next6] using h7) previous)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 : Fin 2) : Prop where
  prior : Terminal5TenSixFourLowSixth.ActualProfile width rows base 5
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f
  width_eight : 8≤width
  value : n=(Q rows base 5).getD 6 0
  bound : n≤8
  entry : (Q rows base 5).take 7=[7,10,6,5,4,5,n]
  G5cut : G5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7
  image5 : (Q rows base 6).take 7=(step 5 ((Q rows base 5).take 7) G5.val).take 7
  G6cut : G6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7
  image6 : (Q rows base 7).take 7=(step 6 ((Q rows base 6).take 7) G6.val).take 7
  G7cut : G7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7
  image7 : (Q rows base 8).take 7=(step 7 ((Q rows base 7).take 7) G7.val).take 7
  G8cut : G8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7
  image8 : (Q rows base 9).take 6=(step 8 ((Q rows base 8).take 7) G8.val).take 6
  G9cut : G9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6
  image9 : (Q rows base 10).take 6=(step 9 ((Q rows base 9).take 6) G9.val).take 6
  G10cut : G10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6
  image10 : (Q rows base 11).take 6=(step 10 ((Q rows base 10).take 6) G10.val).take 6
  gates : SourceGates n G5.val G6.val G7.val
  q6 : (Q rows base 6).take 7=[15,0,13,10,8,10,2*n+G5.val]
  q7 : (Q rows base 7).take 7=
    [10,6,4,5,9,9,(2*n+G5.val+1)%10+(2*n+G5.val+G6.val)/10]
  q11 : (Q rows base 11).take 6=row11 n G5.val G6.val G7.val G8.val G9.val G10.val
  nine_cut_sum : n=4 → G5.val=1 → G6.val+G7.val=1

theorem profile_four_five_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f : Fin 2)
    (old : Terminal5TenSixFourLowSixth.ActualProfile width rows base 5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f) :
    ∃ n : Nat, ∃ G5 G6 G7 G8 G9 G10 : Fin 2,
      ActualProfile width rows base n p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 := by
  have hw7 : 7≤width := old.width_seven
  have hw6 : 6≤width := by omega
  have old5 : a.val=0 := by
    have h := old.source_port
    unfold Terminal5TenSixFourLowSixth.SourcePort at h
    omega
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have len5 : (Q rows base 5).length=width := ports5.1
  let n := (Q rows base 5).getD 6 0
  have entry : (Q rows base 5).take 7=[7,10,6,5,4,5,n] := by
    calc
      _ = (Q rows base 5).take 6++[n] := take_succ_getD _ 6 (by rw [len5]; omega)
      _ = [7,10,6,5,4,5,n] := by rw [old.entry]; rfl
  have nb18 : n≤18 := ports5.2.2.1 n (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨G5,G5cut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 7 (by decide) hw7 7 (by decide)
  change G5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7 at G5cut
  change (Q rows base 6).take 7=(step 5 ((Q rows base 5).take 7) G5.val).take 7 at out5
  have q6 : (Q rows base 6).take 7=row6 n G5.val := by
    simpa only [entry,row6] using out5
  obtain ⟨G6,G6cut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 7 (by decide) hw7 7 (by decide)
  change G6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7 at G6cut
  change (Q rows base 7).take 7=(step 6 ((Q rows base 6).take 7) G6.val).take 7 at out6
  have q7 : (Q rows base 7).take 7=row7 n G5.val G6.val := by
    simpa only [q6,row7] using out6
  obtain ⟨G7,G7cut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 7 (by decide) hw7 7 (by decide)
  change G7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7 at G7cut
  change (Q rows base 8).take 7=(step 7 ((Q rows base 7).take 7) G7.val).take 7 at out7
  have q8 : (Q rows base 8).take 7=row8 n G5.val G6.val G7.val := by
    simpa only [q7,row8] using out7
  obtain ⟨G8,G8cut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 7 (by decide) hw7 6 (by decide)
  change G8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7 at G8cut
  change (Q rows base 9).take 6=(step 8 ((Q rows base 8).take 7) G8.val).take 6 at out8
  have q9 : (Q rows base 9).take 6=row9 n G5.val G6.val G7.val G8.val := by
    simpa only [q8,row9] using out8
  obtain ⟨G9,G9cut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 6 (by decide) hw6 6 (by decide)
  change G9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6 at G9cut
  change (Q rows base 10).take 6=(step 9 ((Q rows base 9).take 6) G9.val).take 6 at out9
  have q10 : (Q rows base 10).take 6=row10 n G5.val G6.val G7.val G8.val G9.val := by
    simpa only [q9,row10] using out9
  obtain ⟨G10,G10cut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 6 (by decide) hw6 6 (by decide)
  change G10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6 at G10cut
  change (Q rows base 11).take 6=(step 10 ((Q rows base 10).take 6) G10.val).take 6 at out10
  have q11 : (Q rows base 11).take 6=row11 n G5.val G6.val G7.val G8.val G9.val G10.val := by
    simpa only [q10,row11] using out10
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 6
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6=
    (n+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7)/10 at rec5
  rw [←old.acut,←G5cut] at rec5
  have gate5 : (n+G5.val)/10=0 := rec5.symm.trans old5
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 6
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6=
    ((Q rows base 7).getD 6 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7)/10 at rec7
  rw [take_value _ _ 7 6 (by decide) q7,←old.ccut,←G7cut] at rec7
  have gate7 : ((row7 n G5.val G6.val).getD 6 0+G7.val)/10=0 :=
    rec7.symm.trans old.selected_cuts.1
  have gates : SourceGates n G5.val G6.val G7.val := ⟨gate5,gate7⟩
  have nb : n≤8 := source_bound n nb18 G5 G6 G7 gates
  have literals := source_rows n nb G5 G6
  have hw8 : 8≤width := by
    by_cases h : 8≤width
    · exact h
    · have seven : width=7 := by omega
      have tail5 := caps_scalar_tail width rows hc (base+5) (by omega)
      have tail6 := caps_scalar_tail width rows hc (base+6) (by omega)
      have tail7 := caps_scalar_tail width rows hc (base+7) (by omega)
      have boundary5 : n=scalar (base+5) := by simpa only [tailDigit,seven] using tail5
      have boundary6 : (Q rows base 6).getD 6 0=scalar (base+6) := by
        simpa only [tailDigit,seven] using tail6
      have boundary7 : (Q rows base 7).getD 6 0=scalar (base+7) := by
        simpa only [tailDigit,seven] using tail7
      exact False.elim (source_width_seven_impossible base n G5 G6 hb nb boundary5
        ((take_value _ _ 7 6 (by decide) q6).symm.trans boundary6)
        ((take_value _ _ 7 6 (by decide) q7).symm.trans boundary7))
  have neck : n=4 → G5.val=1 → G6.val+G7.val=1 := by
    intro n4 g1
    have source : (Q rows base 5).take 7=[7,10,6,5,4,5,4] := by simpa only [n4] using entry
    have image : (Q rows base 6).take 7=[15,0,13,10,8,10,9] := by
      simpa only [n4,g1] using q6.trans literals.1
    have sum := caps_phase6_nine_cut_sum width rows hc base hb hw7 source image
      (G5cut.symm.trans g1)
    rw [←G6cut,←G7cut] at sum
    exact sum
  refine ⟨n,G5,G6,G7,G8,G9,G10,?_⟩
  exact {
    prior := old
    width_eight := hw8
    value := rfl
    bound := nb
    entry := entry
    G5cut := G5cut
    image5 := out5
    G6cut := G6cut
    image6 := out6
    G7cut := G7cut
    image7 := out7
    G8cut := G8cut
    image8 := out8
    G9cut := G9cut
    image9 := out9
    G10cut := G10cut
    image10 := out10
    gates := gates
    q6 := q6.trans literals.1
    q7 := q7.trans literals.2
    q11 := q11
    nine_cut_sum := neck }

theorem profile_high13_excludes_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base n : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 : Fin 2)
    (p : ActualProfile width rows base n p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10)
    (high13 : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1) :
    n≠6 := by
  have hw6 : 6≤width := by have h := p.width_eight; omega
  have five : (Q rows base 11).take 3=[1,7,5] := by
    have h := congrArg (fun q : List Nat => q.take 3) p.prior.q11
    simpa only [List.take_take] using h
  obtain ⟨j,r,g,h,i,q11,rv,_gcut,_hcut,_icut,result⟩ :=
    Terminal11LowSixth.caps_low11_sixth_high_profile width rows hc base hb hw6
      (1 : Fin 2) five high13
  have index4 := (take_value _ _ 6 4 (by decide) q11).symm.trans
    (take_value _ _ 5 4 (by decide) p.prior.q11)
  change [11,16,1,6].getD j.val 0=11 at index4
  have template_case : ∀ j : Fin 4, [11,16,1,6].getD j.val 0=11 → j.val=0 := by
    decide +kernel
  have jzero := template_case j index4
  have src := result.1
  change Terminal11LowSixth.HighSourceCover 1 j.val r.val g.val at src
  unfold Terminal11LowSixth.HighSourceCover at src
  rw [jzero] at src
  have tails : r.val=14 ∨ r.val=18 := by omega
  have join : (row11 n G5.val G6.val G7.val G8.val G9.val G10.val).getD 5 0=r.val :=
    (take_value _ _ 6 5 (by decide) p.q11).symm.trans rv.symm
  intro n6
  have rejected := sixth_source_not_high G5 G6 G7 G8 G9 G10
  rw [n6] at join
  rcases tails with r14 | r18
  · exact rejected.1 (join.trans r14)
  · exact rejected.2 (join.trans r18)

theorem caps_phase5_four_five_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 6=[7,10,6,5,4,5])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ n : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 : Fin 2,
      ActualProfile width rows base n p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 := by
  have entry5 : (Q rows base 5).take 5=[7,10,6,5,4] := by
    have h := congrArg (fun q : List Nat => q.take 5) entry
    simpa only [List.take_take] using h
  obtain ⟨x,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,prior⟩ :=
    Terminal5TenSixFourLowSixth.caps_phase5_four_low_sixth_profile
      width rows hc base hb entry5 five
  have x5 : x=5 := prior.value.trans (take_value _ _ 6 5 (by decide) entry)
  subst x
  obtain ⟨n,G5,G6,G7,G8,G9,G10,p⟩ :=
    profile_four_five_seventh width rows hc base hb p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f prior
  exact ⟨n,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,G5,G6,G7,G8,G9,G10,p⟩

theorem caps_phase5_four_five_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 6=[7,10,6,5,4,5])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    8≤width ∧ (Q rows base 5).getD 6 0≤8 ∧
    ((Q rows base 5).getD 6 0=4 →
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7=1 →
      highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7+
        highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) ∧
    (highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      (Q rows base 5).getD 6 0≠6) := by
  obtain ⟨n,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,G5,G6,G7,G8,G9,G10,p⟩ :=
    caps_phase5_four_five_seventh_profile width rows hc base hb entry five
  refine ⟨p.width_eight,?_,?_,?_⟩
  · simpa only [p.value] using p.bound
  · intro n4 g1
    have sum := p.nine_cut_sum (p.value.trans n4) (p.G5cut.trans g1)
    simpa only [p.G6cut,p.G7cut] using sum
  · intro high13
    have result := profile_high13_excludes_six width rows hc base n hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 p high13
    simpa only [p.value] using result

#print axioms caps_phase6_nine_cut_sum
#print axioms profile_four_five_seventh
#print axioms profile_high13_excludes_six
#print axioms caps_phase5_four_five_seventh_profile
#print axioms caps_phase5_four_five_seventh_values
end W20ScalarT240.Terminal5TenSixFourFiveSeventh

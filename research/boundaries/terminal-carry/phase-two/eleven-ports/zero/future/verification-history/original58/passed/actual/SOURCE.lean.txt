import P196.W20ScalarT240.Terminal2ElevenZeroFutureAlgebra
import P196.W20ScalarT240.Terminal2ElevenZeroActual
import P196.W20ScalarT240.Terminal11ZeroFiveFifthClosed

namespace W20ScalarT240.Terminal2ElevenZeroFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_value := p196SeventyThreeFourteenTakeValue

/-- All fields returned by the accepted phase11-to-phase17 supplier.
The phase13 cut4 and phase17 cut3 are coupled by the same witness. -/
structure ReturnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (c13 : Fin 2) : Prop where
  c13cut : c13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4
  q13 : (Q rows base 13).take 4=[8,6,6,8]
  cut13_three_zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3=0
  cut14_three_one : highCarryAt (Q rows base 14) (scalarCarry (base+14)) 3=1
  cut15_four_one : highCarryAt (Q rows base 15) (scalarCarry (base+15)) 4=1
  q14 : (Q rows base 14).take 4=[17,12,12,16+c13.val]
  q15 : (Q rows base 15).take 4=[8,11,6,10+c13.val]
  q16 : (Q rows base 16).take 4=[17,2,14,1+2*c13.val]
  q17 : (Q rows base 17).take 3=[10,7,6+2*c13.val]
  cut17_three : highCarryAt (Q rows base 17) (scalarCarry (base+17)) 3=c13.val

/-- The entire p0 FifthProfile and its existing TenThird witness remain.
Fresh A5..A8 are cut4; A9/A10 are cut3 and remain distinct from the
older TenThird carries at the same phases. -/
structure FutureProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 c13 : Fin 2) : Prop where
  prior : Terminal2ElevenZero.FifthProfile width rows base b c d B C D
  ten : Terminal5TenThird.ActualProfile width rows base
    (t5 (w4 (v3 0 B.val) C.val) D.val) p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  source_eight : t5 (w4 (v3 0 B.val) C.val) D.val=8
  width_five : 5≤width
  A5cut : A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4
  A6cut : A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4
  A7cut : A7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4
  A8cut : A8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4
  A9cut : A9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3
  A10cut : A10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3
  old7_one : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=1
  old9_one : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2=1
  link7 : (9+A5.val+A7.val)/10=1
  link9 : (v9 (u8 A5.val A7.val) A8.val+A9.val)/10=1
  selected : A5.val=1 ∧ A7.val=1 ∧ A9.val=1
  image5 : (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A5.val).take 4
  image6 : (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) A6.val).take 4
  image7 : (Q rows base 8).take 4=(step 7 ((Q rows base 7).take 4) A7.val).take 4
  image8 : (Q rows base 9).take 3=(step 8 ((Q rows base 8).take 4) A8.val).take 3
  image9 : (Q rows base 10).take 3=(step 9 ((Q rows base 9).take 3) A9.val).take 3
  image10 : (Q rows base 11).take 3=(step 10 ((Q rows base 10).take 3) A10.val).take 3
  q6 : (Q rows base 6).take 4=[15,0,17,11]
  q7 : (Q rows base 7).take 4=[10,6,8,10]
  q8 : (Q rows base 8).take 4=[1,13,17,1]
  q9 : (Q rows base 9).take 3=[5,12,9]
  q10 : (Q rows base 10).take 3=[11,5,0]
  q11 : (Q rows base 11).take 3=[1,7,5]
  later : ReturnProfile width rows base c13

theorem profile_zero_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (b c d B C D : Fin 2)
    (prior : Terminal2ElevenZero.FifthProfile width rows base b c d B C D) :
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 c13 : Fin 2,
      FutureProfile width rows base b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 c13 := by
  have hw5 := prior.prior.prior.width_five
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,ten⟩ := prior.prior.fifth_history
  have sourceOld : (Q rows base 5).getD 2 0=t5 (w4 (v3 0 B.val) C.val) D.val :=
    take_value _ _ 3 2 (by decide) prior.prior.q5
  have sourceNew : (Q rows base 5).getD 2 0=8 :=
    take_value _ _ 4 2 (by decide) prior.q5
  have sourceEight : t5 (w4 (v3 0 B.val) C.val) D.val=8 :=
    sourceOld.symm.trans sourceNew
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=1 := by
    rcases prior.prior.late_selected with low | high
    · have bad : (8 : Nat)=6 := sourceEight.symm.trans low.1
      omega
    · exact high.2.2
  have old9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2=1 :=
    ten.ecut.symm.trans ten.phase9_cut2_one
  obtain ⟨A5,A5cut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at A5cut
  change (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A5.val).take 4 at out5
  have A5b : A5.val≤1 := Nat.le_of_lt_succ A5.isLt
  have q6raw : (Q rows base 6).take 4=[15,0,17,10+A5.val] := by
    simpa only [prior.q5,image5 A5.val A5b] using out5
  obtain ⟨A6,A6cut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw4 4 (by decide)
  change A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4 at A6cut
  change (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) A6.val).take 4 at out6
  have A6b : A6.val≤1 := Nat.le_of_lt_succ A6.isLt
  have q7raw : (Q rows base 7).take 4=[10,6,8,9+A5.val] := by
    simpa only [q6raw,image6 A5.val A6.val A5b A6b] using out6
  obtain ⟨A7,A7cut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw4 4 (by decide)
  change A7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4 at A7cut
  change (Q rows base 8).take 4=(step 7 ((Q rows base 7).take 4) A7.val).take 4 at out7
  have A7b : A7.val≤1 := Nat.le_of_lt_succ A7.isLt
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 3
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=
    ((Q rows base 7).getD 3 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4)/10 at rec7
  rw [old7,take_value _ _ 4 3 (by decide) q7raw,←A7cut] at rec7
  have gate7 : (9+A5.val+A7.val)/10=1 := rec7.symm
  have q8raw : (Q rows base 8).take 4=[1,13,17,u8 A5.val A7.val] := by
    simpa only [q7raw,image7 A5.val A7.val gate7] using out7
  have ub : u8 A5.val A7.val≤18 :=
    Terminal5FourteenThird.mod_sum_bound (9+A5.val) (9+A5.val+A7.val)
  obtain ⟨A8,A8cut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw4 3 (by decide)
  change A8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4 at A8cut
  change (Q rows base 9).take 3=(step 8 ((Q rows base 8).take 4) A8.val).take 3 at out8
  have A8b : A8.val≤1 := Nat.le_of_lt_succ A8.isLt
  have q9raw : (Q rows base 9).take 3=[5,12,v9 (u8 A5.val A7.val) A8.val] := by
    simpa only [q8raw,image8 (u8 A5.val A7.val) A8.val ub A8b] using out8
  obtain ⟨A9,A9cut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 3 (by decide) hw3 3 (by decide)
  change A9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3 at A9cut
  change (Q rows base 10).take 3=(step 9 ((Q rows base 9).take 3) A9.val).take 3 at out9
  have A9b : A9.val≤1 := Nat.le_of_lt_succ A9.isLt
  have len9 : (Q rows base 9).length=width :=
    (caps_head_data width rows hc (base+9) (by omega)).source_length
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 2
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2=
    ((Q rows base 9).getD 2 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3)/10 at rec9
  rw [old9,take_value _ _ 3 2 (by decide) q9raw,←A9cut] at rec9
  have gate9 : (v9 (u8 A5.val A7.val) A8.val+A9.val)/10=1 := rec9.symm
  have picked := selected A5.val A7.val A8.val A9.val A5b A7b A8b A9b gate7 gate9
  have q6 : (Q rows base 6).take 4=[15,0,17,11] := by
    simpa only [picked.1] using q6raw
  have q7 : (Q rows base 7).take 4=[10,6,8,10] := by
    simpa only [picked.1] using q7raw
  have q8 : (Q rows base 8).take 4=[1,13,17,1] := by
    simpa only [picked.2.2.1] using q8raw
  have q9 : (Q rows base 9).take 3=[5,12,9] := by
    simpa only [picked.2.2.2.1] using q9raw
  have q10 : (Q rows base 10).take 3=[11,5,0] := by
    simpa only [q9,picked.2.2.2.2,image9] using out9
  obtain ⟨A10,A10cut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw3 3 (by decide)
  change A10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3 at A10cut
  change (Q rows base 11).take 3=(step 10 ((Q rows base 10).take 3) A10.val).take 3 at out10
  have A10b : A10.val≤1 := Nat.le_of_lt_succ A10.isLt
  have q11 : (Q rows base 11).take 3=[1,7,5] := by
    simpa only [q10,image10 A10.val A10b] using out10
  obtain ⟨c13,c13cut,q13,h13,h14,h15,q14,q15,q16,q17,h17⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase13_low11_eight_future
      width rows hc base hb hw5 (⟨1,by decide⟩ : Fin 2) q11
  refine ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,c13,?_⟩
  exact {
    prior := prior
    ten := ten
    source_eight := sourceEight
    width_five := hw5
    A5cut := A5cut
    A6cut := A6cut
    A7cut := A7cut
    A8cut := A8cut
    A9cut := A9cut
    A10cut := A10cut
    old7_one := old7
    old9_one := old9
    link7 := gate7
    link9 := gate9
    selected := ⟨picked.1,picked.2.1,picked.2.2.2.2⟩
    image5 := out5
    image6 := out6
    image7 := out7
    image8 := out8
    image9 := out9
    image10 := out10
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    q10 := q10
    q11 := q11
    later := ⟨c13cut,q13,h13,h14,h15,q14,q15,q16,q17,h17⟩ }

theorem caps_phase2_eleven_zero_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,0]) :
    ∃ b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 c13 : Fin 2,
      FutureProfile width rows base b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 c13 := by
  obtain ⟨b,c,d,B,C,D,prior⟩ :=
    Terminal2ElevenZero.caps_phase2_eleven_zero_profile width rows hc base hb entry
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,c13,p⟩ :=
    profile_zero_future width rows hc base hb b c d B C D prior
  exact ⟨b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,c13,p⟩

theorem caps_phase2_eleven_zero_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,0]) :
    ∃ c13 : Fin 2,
      (rows.getD (base+11) []).take 3=[1,7,5] ∧
      (rows.getD (base+13) []).take 4=[8,6,6,8] ∧
      (rows.getD (base+17) []).take 3=[10,7,6+2*c13.val] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=c13.val := by
  obtain ⟨b,c,d,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,c13,p⟩ :=
    caps_phase2_eleven_zero_future_profile width rows hc base hb entry
  exact ⟨c13,p.q11,p.later.q13,p.later.q17,p.later.cut17_three⟩

#print axioms profile_zero_future
#print axioms caps_phase2_eleven_zero_future_profile
#print axioms caps_phase2_eleven_zero_future_values
end W20ScalarT240.Terminal2ElevenZeroFuture

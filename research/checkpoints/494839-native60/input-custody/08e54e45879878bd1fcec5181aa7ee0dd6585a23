import P196.W20ScalarT240.Terminal5TenSixFourthAlgebra
import P196.W20ScalarT240.Terminal5TenThirdActual
import P196.W20ScalarT240.Terminal11SevenFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal5TenSixFourth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev actual_edge := p196FiveFourteenEdge
elab "p196FiveTenSixTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5FourteenThirdActual
    `W20ScalarT240.Terminal5FourteenThird.take_value)
private abbrev take_value := p196FiveTenSixTakeValue
abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

private theorem extend_three (q : List Nat) (a b c : Nat)
    (hp : q.take 3=[a,b,c]) (hl : 4≤q.length) :
    q.take 4=[a,b,c,q.getD 3 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws => simp_all

/-- The SAME TenThird profile retains its four older cut2 witnesses and
six older witnesses. A5..A8 are fresh cut4s; A9/A10 are fresh cut3s. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base w : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop where
  prior : Terminal5TenThird.ActualProfile width rows base 6 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  width_four : 4≤width
  entry : (Q rows base 5).take 4=[7,10,6,w]
  A5cut : A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4
  A6cut : A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4
  A7cut : A7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4
  A8cut : A8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4
  A9cut : A9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3
  A10cut : A10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3
  old5_zero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0
  old7_zero : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=0
  old9_one : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2=1
  link5 : (w+A5.val)/10=0
  link7 : (v7 (u6 w A5.val) A6.val+A7.val)/10=0
  link9 : (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val+A9.val)/10=1
  bound11 : l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val≤6
  q6 : (Q rows base 6).take 4=[15,0,13,u6 w A5.val]
  q7 : (Q rows base 7).take 4=[10,6,4,v7 (u6 w A5.val) A6.val]
  q8 : (Q rows base 8).take 4=[1,13,8,w8 (v7 (u6 w A5.val) A6.val) A7.val]
  q9 : (Q rows base 9).take 3=[5,12,y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val]
  q10 : (Q rows base 10).take 3=[11,5,z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val]
  q11 : (Q rows base 11).take 3=[1,7,l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val]
  selected : Selection w A5.val A6.val A7.val

theorem profile_fourth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (ten : Terminal5TenThird.ActualProfile width rows base 6 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10)
    (entry : (Q rows base 5).take 4=[7,10,6,w]) :
    ∃ A5 A6 A7 A8 A9 A10 : Fin 2,
      ActualProfile width rows base w p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have oldCuts : a5.val=0 ∧ c7.val=0 := by
    have h := ten.selected
    unfold Terminal5TenThird.Selection at h
    omega
  have old5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0 :=
    ten.acut.symm.trans oldCuts.1
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=0 :=
    ten.ccut.symm.trans oldCuts.2
  have old9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2=1 :=
    ten.ecut.symm.trans ten.phase9_cut2_one
  obtain ⟨A5,A5cut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at A5cut
  change (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A5.val).take 4 at out5
  have A5b : A5.val≤1 := Nat.le_of_lt_succ A5.isLt
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
    ((Q rows base 5).getD 3 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
  rw [old5,take_value _ _ 4 3 (by decide) entry,←A5cut] at rec5
  have gate5 : (w+A5.val)/10=0 := rec5.symm
  have xb : u6 w A5.val≤18 := by unfold u6; omega
  have q6 : (Q rows base 6).take 4=[15,0,13,u6 w A5.val] := by
    simpa only [entry,image5 w A5.val gate5] using out5
  obtain ⟨A6,A6cut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw4 4 (by decide)
  change A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4 at A6cut
  change (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) A6.val).take 4 at out6
  have A6b : A6.val≤1 := Nat.le_of_lt_succ A6.isLt
  have q7 : (Q rows base 7).take 4=[10,6,4,v7 (u6 w A5.val) A6.val] := by
    simpa only [q6,image6 (u6 w A5.val) A6.val xb A6b] using out6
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
  rw [old7,take_value _ _ 4 3 (by decide) q7,←A7cut] at rec7
  have gate7 : (v7 (u6 w A5.val) A6.val+A7.val)/10=0 := rec7.symm
  have yb : w8 (v7 (u6 w A5.val) A6.val) A7.val≤18 := by unfold w8; omega
  have q8 : (Q rows base 8).take 4=[1,13,8,w8 (v7 (u6 w A5.val) A6.val) A7.val] := by
    simpa only [q7,image7 (v7 (u6 w A5.val) A6.val) A7.val gate7] using out7
  obtain ⟨A8,A8cut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw4 3 (by decide)
  change A8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4 at A8cut
  change (Q rows base 9).take 3=(step 8 ((Q rows base 8).take 4) A8.val).take 3 at out8
  have A8b : A8.val≤1 := Nat.le_of_lt_succ A8.isLt
  have q9 : (Q rows base 9).take 3=[5,12,y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val] := by
    simpa only [q8,image8 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val yb A8b] using out8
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
  rw [old9,take_value _ _ 3 2 (by decide) q9,←A9cut] at rec9
  have gate9 : (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val+A9.val)/10=1 := rec9.symm
  have q10 : (Q rows base 10).take 3=[11,5,z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val] := by
    simpa only [q9,image9 _ A9.val gate9] using out9
  have zb : z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val≤18 := by
    unfold z10
    omega
  obtain ⟨A10,A10cut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw3 3 (by decide)
  change A10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3 at A10cut
  change (Q rows base 11).take 3=(step 10 ((Q rows base 10).take 3) A10.val).take 3 at out10
  have A10b : A10.val≤1 := Nat.le_of_lt_succ A10.isLt
  have q11 : (Q rows base 11).take 3=[1,7,l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val] := by
    simpa only [q10,image10 _ A10.val zb A10b] using out10
  have bound11 : l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val≤6 := by
    apply Classical.byContradiction
    intro bad
    have lower : 6≤l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val := by omega
    have exactSix := (Terminal11SevenFuture.caps_phase11_17_third_six
      width rows hc base hb hw3 _ lower q11).1
    omega
  have picked := selected w A5.val A6.val A7.val A8.val A9.val A10.val
    A5b A6b A7b A8b A9b A10b gate5 gate7 gate9 bound11
  exact ⟨A5,A6,A7,A8,A9,A10,⟨ten,hw4,entry,A5cut,A6cut,A7cut,A8cut,A9cut,A10cut,
    old5,old7,old9,gate5,gate7,gate9,bound11,q6,q7,q8,q9,q10,q11,picked⟩⟩

theorem profile_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2)
    (p : ActualProfile width rows base 4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10) :
    False := by
  have chosen := four_port A5.val A6.val A7.val p.selected
  have q6 : (Q rows base 6).take 4=[15,0,13,9] := by
    simpa only [chosen.1,u6] using p.q6
  have high6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4=0 :=
    p.A6cut.symm.trans chosen.2.1
  have high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=0 :=
    p.A7cut.symm.trans chosen.2.2
  have low6 : lowCarryAt (Q rows base 6) (leftLow (base+6) (cut (base+6))) 4=1 := by
    unfold lowCarryAt
    rw [q6]
    rcases hb with rfl | rfl | rfl <;> decide
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have value6 : (Q rows base 6).getD 3 0=9 := take_value _ _ 4 3 (by decide) q6
  have previous : highDigitAt (Q rows base 6) (scalarCarry (base+6)) (4-1)=9 := by
    change highDigitAt (Q rows base 6) (scalarCarry (base+6)) 3=9
    rw [highDigitAt_eq _ _ 3 (by rw [len6]; have hw := p.width_four; omega),value6,high6]
  have prev : base+6-1=base+5 := by omega
  have next5 : (base+5+1)%240=base+6 := by omega
  have next6 : (base+6+1)%240=base+7 := by omega
  have edge5 : edgeB width (base+6-1) (Q rows base 5) (Q rows base 6)=true := by
    simpa only [Q,prev,next5] using actual_edge width rows hc (base+5) (by omega)
  have edge6 : edgeB width (base+6) (Q rows base 6) (Q rows base 7)=true := by
    simpa only [Q,next6] using actual_edge width rows hc (base+6) (by omega)
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+6)
    (Q rows base 5) (Q rows base 6) (Q rows base 7) edge5 edge6
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    4 (by decide) p.width_four low6 high6
    (by simpa only [next6] using high7) previous

theorem caps_phase5_ten_six_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+5) []).take 3=[7,10,6]) :
    ∃ w : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2,
      ActualProfile width rows base w p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 ∧
      w∈[0,1,5,6] := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,ten⟩ :=
    Terminal5TenThird.caps_phase5_ten_third_profile width rows hc base hb 6 entry
  have hw4 := caps_width_four width rows hc
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  let w := (Q rows base 5).getD 3 0
  have raw5 : (Q rows base 5).take 4=[7,10,6,w] :=
    extend_three _ 7 10 6 entry (by rw [len5]; exact hw4)
  obtain ⟨A5,A6,A7,A8,A9,A10,p⟩ := profile_fourth width rows hc base hb w
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 ten raw5
  have old := selected_values w A5.val A6.val A7.val p.selected
  have notFour : w≠4 := by
    intro eq
    have p4 : ActualProfile width rows base 4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
      simpa only [eq] using p
    exact profile_four_excluded width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 p4
  have values : w∈[0,1,5,6] := by
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at old ⊢
    omega
  exact ⟨w,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,p,values⟩

theorem caps_phase5_ten_six_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+5) []).take 3=[7,10,6]) :
    (rows.getD (base+5) []).getD 3 0∈[0,1,5,6] := by
  obtain ⟨w,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,p,values⟩ :=
    caps_phase5_ten_six_fourth_profile width rows hc base hb entry
  have value : (Q rows base 5).getD 3 0=w :=
    take_value _ _ 4 3 (by decide) p.entry
  change (Q rows base 5).getD 3 0∈[0,1,5,6]
  rw [value]
  exact values

#print axioms profile_fourth
#print axioms profile_four_excluded
#print axioms caps_phase5_ten_six_fourth_profile
#print axioms caps_phase5_ten_six_fourth_values
end W20ScalarT240.Terminal5TenSixFourth

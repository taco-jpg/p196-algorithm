import P196.W20ScalarT240.Terminal73SixteenClosedAlgebra
import P196.W20ScalarT240.Terminal73SixteenFourthPortsActual
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal73SixteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_edge := p196LateLowerEdge

theorem caps_phase73_sixteen_incoming_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    ∃ c : Fin 2,
      c.val=highCarryAt (Q rows base 71) (scalarCarry (base+71)) 3 ∧
      (Q rows base 72).take 5=[7,13,8+9*c.val,8,9] ∧
      highCarryAt (Q rows base 72) (scalarCarry (base+72)) 5=1 ∧
      lowCarryAt (Q rows base 72) (leftLow (base+72) (cut (base+72))) 5=0 ∧
      highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=1 ∧
      highDigitAt (Q rows base 72) (scalarCarry (base+72)) 4=0 := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  obtain ⟨u,z,a,b,c,d,prior⟩ :=
    Terminal69Third.caps_phase69_third_profile width rows hc base hb
  obtain ⟨v,A,B,C,D,E,F,G,later⟩ :=
    Terminal73SixteenFourthPorts.caps_phase73_sixteen_fourth_profile
      width rows hc base hb entry
  have q73four : (Q rows base 73).take 4=[11,12,16,18] := by
    simpa only [later.selected.1] using later.q73
  have cut73four : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=1 :=
    later.acut.symm.trans later.selected.2
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  let w0 := (Q rows base 72).getD 3 0
  have raw72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w0] := by
    calc
      _ = (Q rows base 72).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports72.1]; omega)
      _ = [7,13,8+9*c.val,w0] := by rw [prior.literal72]; rfl
  have wb : w0≤18 := ports72.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw72four]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w.val] := raw72four
  obtain ⟨a4,_a4cut,out4⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have model4 : (step 72 [7,13,8+9*c.val,w.val] a4.val).take 3=[11,12,16] := by
    change (Q rows base 73).take 3=
      (step 72 ((Q rows base 72).take 4) a4.val).take 3 at out4
    rw [q72four] at out4
    exact out4.symm.trans entry
  have choices := third_inverse c w a4 model4
  let x0 := (Q rows base 72).getD 4 0
  have raw72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x0] := by
    calc
      _ = (Q rows base 72).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports72.1]; omega)
      _ = [7,13,8+9*c.val,w.val,x0] := by rw [q72four]; rfl
  have xb : x0≤18 := ports72.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw72five]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val] := raw72five
  obtain ⟨a5,a5cut,out5⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have model5 : (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).take 4=
      [11,12,16,18] := by
    change (Q rows base 73).take 4=
      (step 72 ((Q rows base 72).take 5) a5.val).take 4 at out5
    rw [q72five] at out5
    exact out5.symm.trans q73four
  have fourth : (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).getD 3 0=18 :=
    take_value _ _ 4 3 (by decide) model5
  have w8 : w.val=8 := by
    rcases choices with w8 | w17
    · exact w8
    · have upper := seventeen_fourth_upper c x a5
      have actual18 : (step 72 [7,13,8+9*c.val,17,x.val] a5.val).getD 3 0=18 := by
        simpa only [w17] using fourth
      omega
  have fourth8 : (step 72 [7,13,8+9*c.val,8,x.val] a5.val).getD 3 0=18 := by
    simpa only [w8] using fourth
  have equation : x.val%10+(8+(x.val+a5.val)/10)%10=18 :=
    (eight_fourth c x.val a5.val).symm.trans fourth8
  have forced := Terminal73SixteenFourthPorts.fourth_inverse x a5 equation
  have q72fixed : (Q rows base 72).take 5=[7,13,8+9*c.val,8,9] := by
    simpa only [w8,forced.1] using q72five
  have cut72five : highCarryAt (Q rows base 72) (scalarCarry (base+72)) 5=1 :=
    a5cut.symm.trans forced.2
  have low72five : lowCarryAt (Q rows base 72)
      (leftLow (base+72) (cut (base+72))) 5=0 := by
    change (norm ((Q rows base 72).take 5)
      (leftLow (base+72) (cut (base+72)))).2=0
    rw [q72fixed]
    exact low_eight_nine c _ (leftLow_le_one _ _)
  have index4 : 4<(Q rows base 72).length := by rw [ports72.1]; omega
  have value9 : (Q rows base 72).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q72fixed
  have previous : highDigitAt (Q rows base 72) (scalarCarry (base+72)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 index4,value9,cut72five]
  exact ⟨c,prior.ccut,q72fixed,cut72five,low72five,cut73four,previous⟩

theorem caps_phase73_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) : False := by
  obtain ⟨c,_ccut,_prefix72,cut72,low72,cut73,previous⟩ :=
    caps_phase73_sixteen_incoming_trap width rows hc base hb entry
  have hw5 : 5≤width := caps_width_five width rows hc
  have before : base+72-1=base+71 := by omega
  have next71 : (base+71+1)%240=base+72 := by omega
  have next72 : (base+72+1)%240=base+73 := by omega
  have edge71 := actual_edge width rows hc (base+71) (by omega)
  have edge72 := actual_edge width rows hc (base+72) (by omega)
  rw [next71] at edge71
  rw [next72] at edge72
  have edgeA : edgeB width (base+72-1) (Q rows base 71) (Q rows base 72)=true := by
    simpa only [before] using edge71
  have clockA : clock (base+72-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+72-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+72)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+72)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have highC : highCarryAt (Q rows base 73)
      (scalarCarry ((base+72+1)%240)) (5-1)=1 := by
    simpa only [next72] using cut73
  exact MovingColumnTrap.moving_no_trap width (base+72)
    (Q rows base 71) (Q rows base 72) (Q rows base 73)
    edgeA edge72 clockA advanceA clockB advanceB 5 (by decide) hw5
    low72 cut72 highC previous

theorem caps_phase73_third_ne_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (Q rows base 73).getD 2 0≠16 := by
  intro h
  obtain ⟨z,a,b,c,p⟩ :=
    Terminal73ThirdLower.caps_phase73_third_lower_profile width rows hc base hb
  have entry : (Q rows base 73).take 3=[11,12,16] := by
    simpa only [p.zval,h] using p.q73
  exact caps_phase73_sixteen_excluded width rows hc base hb entry

theorem caps_phase73_third_upper_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (Q rows base 73).getD 2 0≤15 := by
  obtain ⟨z,a,b,c,p⟩ :=
    Terminal73ThirdLower.caps_phase73_third_lower_profile width rows hc base hb
  have zb : z.val≤18 := Nat.le_of_lt_succ z.isLt
  have upper : (Q rows base 73).getD 2 0≤18 := by
    simpa only [p.zval] using zb
  have not16 := caps_phase73_third_ne_sixteen width rows hc base hb
  have banned := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
    width rows hc base hb
  have not17 : (Q rows base 73).getD 2 0≠17 := by
    intro h
    exact banned (by simp only [h,List.mem_cons,List.not_mem_nil,or_false,true_or])
  have not18 : (Q rows base 73).getD 2 0≠18 := by
    intro h
    exact banned (by simp only [h,List.mem_cons,List.not_mem_nil,or_false,or_true])
  omega

#print axioms caps_phase73_sixteen_incoming_trap
#print axioms caps_phase73_sixteen_excluded
#print axioms caps_phase73_third_ne_sixteen
#print axioms caps_phase73_third_upper_fifteen
end W20ScalarT240.Terminal73SixteenClosed

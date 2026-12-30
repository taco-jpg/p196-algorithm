import Lean
import P196.W20ScalarT240.Terminal73TwelveEightFourteenClosedAlgebra
import P196.W20ScalarT240.Terminal73TwelveEightFifthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal73TwelveEightFourteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196TwelveIncomingTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

private theorem width_six (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (c : Fin 2) (w x : Fin 19)
    (source : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val])
    (hx : x.val=4 ∨ x.val=13)
    (entry : (Q rows base 73).take 5=[11,12,12,8,14]) : 6≤width := by
  have hw5 := caps_width_five width rows hc
  by_cases h6 : 6≤width
  · exact h6
  have width5 : width=5 := by omega
  subst width
  exfalso
  have next : (base+72+1)%240=base+73 := by omega
  have edge := actual_edge 5 rows hc (base+72) (by omega)
  rw [next] at edge
  have ports := edge_ports 5 (base+72) _ _ edge
  have whole : Q rows base 72=[7,13,8+9*c.val,w.val,x.val] := by
    have cropped : (Q rows base 72).take 5=Q rows base 72 :=
      List.take_of_length_le (Nat.le_of_eq ports.1)
    exact cropped.symm.trans source
  have ha : advance (base+72)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have unpacked := edge
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at unpacked
  have outgoing := unpacked.2
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at outgoing
  have value := congrArg (fun q : List Nat => q.getD 4 0) outgoing.2
  change ((rawWindow 5 (base+72) (Q rows base 72)).drop 1).getD 4 0=
    (Q rows base 73).getD 4 0 at value
  rw [whole] at value
  have fourteen : (Q rows base 73).getD 4 0=14 :=
    take_value _ _ 5 4 (by decide) entry
  exact physical_last_not_fourteen base 7 13 (8+9*c.val) w.val x.val hb hx
    (value.trans fourteen)

structure TrapProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (c : Fin 2) (w : Fin 19) : Prop where
  prior : ∃ x : Fin 19, ∃ a b d e f g h : Fin 2,
    Terminal73TwelveEightFifth.ActualProfile width rows base x a b d e f g h
  width6 : 6≤width
  ccut : c.val=highCarryAt (Q rows base 71) (scalarCarry (base+71)) 3
  wvalues : w.val=4 ∨ w.val=13
  q72 : (Q rows base 72).take 6=[7,13,8+9*c.val,w.val,4,9]
  cut72six : highCarryAt (Q rows base 72) (scalarCarry (base+72)) 6=1
  low72six : lowCarryAt (Q rows base 72) (leftLow (base+72) (cut (base+72))) 6=0
  cut73five : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 5=1
  previous : highDigitAt (Q rows base 72) (scalarCarry (base+72)) 5=0

theorem caps_phase73_twelve_eight_fourteen_incoming_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 5=[11,12,12,8,14]) :
    ∃ c : Fin 2, ∃ w : Fin 19, TrapProfile width rows base c w := by
  have entry4 : (Q rows base 73).take 4=[11,12,12,8] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using
      congrArg (List.take 4) entry
  obtain ⟨x,A,B,C,D,E,F,G,p⟩ :=
    Terminal73TwelveEightFifth.caps_phase73_twelve_eight_fifth_profile
      width rows hc base hb entry4
  obtain ⟨u,z,a69,b70,c71,d72,w72,x72,a4,a5,ip⟩ := p.incoming
  have eight : (Q rows base 73).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) entry4
  have xchoices : x72.val=4 ∨ x72.val=13 := ip.eight_inverse eight
  have hw6 := width_six width rows hc base hb c71 w72 x72 ip.q72five xchoices entry
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  let y0 := (Q rows base 72).getD 5 0
  have raw72 : (Q rows base 72).take 6=[7,13,8+9*c71.val,w72.val,x72.val,y0] := by
    calc
      _ = (Q rows base 72).take 5 ++ [y0] :=
        take_succ_getD _ 5 (by rw [ports72.1]; omega)
      _ = [7,13,8+9*c71.val,w72.val,x72.val,y0] := by rw [ip.q72five]
  have yb : y0≤18 := ports72.2.2.1 y0
    (List.mem_of_mem_take (by rw [raw72]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q72 : (Q rows base 72).take 6=[7,13,8+9*c71.val,w72.val,x72.val,y.val] := raw72
  obtain ⟨a6,a6cut,out6⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have image : (step 72 [7,13,8+9*c71.val,w72.val,x72.val,y.val] a6.val).take 5=
      [11,12,12,8,14] := by
    change (Q rows base 73).take 5=
      (step 72 ((Q rows base 72).take 6) a6.val).take 5 at out6
    rw [q72] at out6
    exact out6.symm.trans entry
  have last : (step 72 [7,13,8+9*c71.val,w72.val,x72.val,y.val] a6.val).getD 4 0=14 :=
    take_value _ _ 5 4 (by decide) image
  have forced := fifth_fourteen_inverse c71 w72 x72 y a6 ip.fourth72 xchoices last
  have fixed72 : (Q rows base 72).take 6=[7,13,8+9*c71.val,w72.val,4,9] := by
    simpa only [forced.1,forced.2.1] using q72
  have cut72six : highCarryAt (Q rows base 72) (scalarCarry (base+72)) 6=1 :=
    a6cut.symm.trans forced.2.2
  have low72six : lowCarryAt (Q rows base 72)
      (leftLow (base+72) (cut (base+72))) 6=0 := by
    change (norm ((Q rows base 72).take 6) (leftLow (base+72) (cut (base+72)))).2=0
    rw [fixed72]
    exact low_four_nine c71 w72.val _ ip.fourth72 (leftLow_le_one _ _)
  have value9 : (Q rows base 72).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) fixed72
  have previous : highDigitAt (Q rows base 72) (scalarCarry (base+72)) 5=0 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports72.1]; omega),value9,cut72six]
  exact ⟨c71,w72,{
    prior := ⟨x,A,B,C,D,E,F,G,p⟩
    width6 := hw6
    ccut := ip.prior.ccut
    wvalues := ip.fourth72
    q72 := fixed72
    cut72six := cut72six
    low72six := low72six
    cut73five := p.cut73_five
    previous := previous }⟩

theorem caps_phase73_twelve_eight_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 5=[11,12,12,8,14]) : False := by
  obtain ⟨c,w,p⟩ := caps_phase73_twelve_eight_fourteen_incoming_trap
    width rows hc base hb entry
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
      (scalarCarry ((base+72+1)%240)) (6-1)=1 := by
    simpa only [next72] using p.cut73five
  exact MovingColumnTrap.moving_no_trap width (base+72)
    (Q rows base 71) (Q rows base 72) (Q rows base 73)
    edgeA edge72 clockA advanceA clockB advanceB 6 (by decide) p.width6
    p.low72six p.cut72six highC p.previous

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ x : Fin 19, ∃ a b c d e f g : Fin 2,
    Terminal73TwelveEightFifth.ActualProfile width rows base x a b c d e f g
  q73 : (Q rows base 73).take 5=[11,12,12,8,9]
  cut73five : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 5=1

theorem caps_phase73_twelve_eight_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) :
    ActualProfile width rows base := by
  obtain ⟨x,a,b,c,d,e,f,g,p⟩ :=
    Terminal73TwelveEightFifth.caps_phase73_twelve_eight_fifth_profile
      width rows hc base hb entry
  have value9 : x.val=9 := by
    rcases p.xvalues with nine | fourteen
    · exact nine
    · have bad : (Q rows base 73).take 5=[11,12,12,8,14] := by
        simpa only [fourteen] using p.q73
      exact False.elim (caps_phase73_twelve_eight_fourteen_excluded width rows hc base hb bad)
  exact {
    prior := ⟨x,a,b,c,d,e,f,g,p⟩
    q73 := by simpa only [value9] using p.q73
    cut73five := p.cut73_five }

#print axioms caps_phase73_twelve_eight_fourteen_incoming_trap
#print axioms caps_phase73_twelve_eight_fourteen_excluded
#print axioms caps_phase73_twelve_eight_nine_profile
end W20ScalarT240.Terminal73TwelveEightFourteenClosed

import P196.W20ScalarT240.Terminal73SixteenFourthPortsActual
import P196.W20ScalarT240.Terminal69OneFourthRefinedActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal69OneFiveClosed
open ColumnNormalization Terminal76Boundary
open Terminal73SixteenFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤78) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) (by omega)
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem take_observation (q p : List Nat) (n i : Nat)
    (hi : i<n) (h : q.take n=p.take n) : q.getD i 0=p.getD i 0 := by
  have observed := take_value q (p.take n) n i hi h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]
    using observed

theorem caps_phase72_eight_phase73_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q72 : (rows.getD (base+72) []).take 4=[7,13,8,8])
    (fourth73 : (rows.getD (base+73) []).getD 3 0=18)
    (cut73four : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4=1) :
    False := by
  have hw5 := caps_width_five width rows hc
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let r0 := (rows.getD (base+72) []).getD 4 0
  have q72r : (rows.getD (base+72) []).take 5=[7,13,8,8,r0] := by
    calc
      _ = (rows.getD (base+72) []).take 4 ++ [r0] :=
        take_succ_getD _ 4 (by rw [ports72.1]; omega)
      _ = [7,13,8,8,r0] := by rw [q72]; rfl
  have rb : r0≤18 :=
    ports72.2.2.1 _ (List.mem_of_mem_take (by rw [q72r]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q72r' : (rows.getD (base+72) []).take 5=[7,13,8,8,r.val] := q72r
  obtain ⟨d,dcut,image72five⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide)
    5 (by decide) hw5 4 (by decide)
  rw [q72r'] at image72five
  have fourthImage : (rows.getD (base+73) []).getD 3 0=
      r.val%10+(8+(r.val+d.val)/10)%10 := by
    have observed := take_observation _ _ 4 3 (by decide) image72five
    exact observed.trans (coordinate_fourth r.val d.val)
  obtain ⟨rnine,done⟩ := fourth_inverse r d (fourthImage.symm.trans fourth73)
  have q72five : (rows.getD (base+72) []).take 5=[7,13,8,8,9] := by
    simpa only [rnine] using q72r'
  have cut72five : highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5=1 :=
    dcut.symm.trans done
  let ell : Fin 2 := ⟨leftLow (base+72) (cut (base+72)),
    Nat.lt_succ_of_le (leftLow_le_one (base+72) (cut (base+72)))⟩
  have low72five :
      lowCarryAt (rows.getD (base+72) []) (leftLow (base+72) (cut (base+72))) 5=0 := by
    change (norm ((rows.getD (base+72) []).take 5) ell.val).2=0
    rw [q72five]
    exact (low_ports ell).1
  have hw6 : 6≤width := by
    by_cases h : 6≤width
    · exact h
    · have hwEq : width=5 := by omega
      have equal :
          lowCarryAt (rows.getD (base+72) []) (leftLow (base+72) (cut (base+72))) 5=
          highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5 := by
        simpa only [hwEq] using
          ports72.2.2.2.2.2.2.1.trans ports72.2.2.2.2.2.2.2.2.symm
      rw [low72five,cut72five] at equal
      omega
  let v0 := (rows.getD (base+72) []).getD 5 0
  have q72v : (rows.getD (base+72) []).take 6=[7,13,8,8,9,v0] := by
    calc
      _ = (rows.getD (base+72) []).take 5 ++ [v0] :=
        take_succ_getD _ 5 (by rw [ports72.1]; omega)
      _ = [7,13,8,8,9,v0] := by rw [q72five]; rfl
  have vb : v0≤18 :=
    ports72.2.2.1 _ (List.mem_of_mem_take (by rw [q72v]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have q72v' : (rows.getD (base+72) []).take 6=[7,13,8,8,9,v.val] := q72v
  obtain ⟨a,acut,image72six⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide)
    6 (by decide) hw6 5 (by decide)
  have rec72 := actual_cut width rows hc (base+72) (by omega) 5 hw6
    [7,13,8,8,9,v.val] q72v' a acut
  have gate72 : (v.val+a.val)/10=1 := by
    change highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5=
      (v.val+a.val)/10 at rec72
    exact rec72.symm.trans cut72five
  rw [q72v'] at image72six
  have fifthImage : (rows.getD (base+73) []).getD 4 0=v.val%10 := by
    have observed := take_observation _ _ 5 4 (by decide) image72six
    have coordinate := observed.trans (coordinate_fifth v.val a.val)
    simpa only [gate72,show (9+1)%10=0 from rfl,Nat.add_zero] using coordinate
  let k : Fin 2 := ⟨highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5,
    Nat.lt_succ_of_le (ports73.2.2.2.2.1 5)⟩
  have kcut : k.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5 := rfl
  have rec73 := highCarryAt_eq (rows.getD (base+73) []) (scalarCarry (base+73))
    4 (by rw [ports73.1]; omega)
  change highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4=
    ((rows.getD (base+73) []).getD 4 0+
      highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5)/10 at rec73
  rw [cut73four,fifthImage,←kcut] at rec73
  obtain ⟨vnine,aone,kone⟩ := sixth_inverse v a k gate72 rec73.symm
  have q72six : (rows.getD (base+72) []).take 6=[7,13,8,8,9,9] := by
    simpa only [vnine] using q72v'
  have cut72six : highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 6=1 :=
    acut.symm.trans aone
  have cut73five : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1 :=
    kcut.symm.trans kone
  have low72six :
      lowCarryAt (rows.getD (base+72) []) (leftLow (base+72) (cut (base+72))) 6=0 := by
    change (norm ((rows.getD (base+72) []).take 6) ell.val).2=0
    rw [q72six]
    exact (low_ports ell).2
  have previous : highDigitAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5=0 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports72.1]; omega)]
    change ((rows.getD (base+72) []).getD 5 0+
      highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 6)%10=0
    rw [take_value _ _ 6 5 (by decide) q72six,cut72six]
    rfl
  have clocks : clock (base+72-1)=0 ∧ advance (base+72-1)≠1 ∧
      clock (base+72)=1 ∧ advance (base+72)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have phase71 : base+72-1=base+71 := by omega
  have edge71 : edgeB width (base+72-1) (rows.getD (base+71) [])
      (rows.getD (base+72) [])=true := by
    simpa only [phase71] using phase_edge width rows hc base hb 71 (by decide)
  have edge72 : edgeB width (base+72) (rows.getD (base+72) [])
      (rows.getD (base+73) [])=true :=
    phase_edge width rows hc base hb 72 (by decide)
  have next : (base+72+1)%240=base+73 := by
    have hn : base+72+1<240 := by omega
    rw [Nat.mod_eq_of_lt hn]
    omega
  exact MovingColumnTrap.moving_no_trap width (base+72)
    (rows.getD (base+71) []) (rows.getD (base+72) []) (rows.getD (base+73) [])
    edge71 edge72 clocks.1 clocks.2.1 clocks.2.2.1 clocks.2.2.2
    6 (by decide) hw6 low72six cut72six
    (by simpa only [next] using cut73five) previous

theorem caps_phase69_one_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,5]) : False := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have small : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  obtain ⟨w,a,b,c,d,prior69⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb small
  have wval : w.val=5 := prior69.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have weq : w=(5 : Fin 19) := Fin.ext wval
  subst w
  have third73 := Terminal69OneFourthRefined.caps_phase69_one_five_third73_sixteen
    width rows hc base hb entry
  have model73 : (Terminal69OneFourth.row73 5 a b c d).getD 2 0=16 :=
    (take_value _ _ 3 2 (by decide) prior69.q73).symm.trans third73
  have q72 : (rows.getD (base+72) []).take 4=[7,13,8,8] :=
    prior69.q72.trans (five_prefix a b c d model73)
  have pair73 := Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have q73 : (rows.getD (base+73) []).take 3=[11,12,16] := by
    calc
      _ = (rows.getD (base+73) []).take 2 ++
          [(rows.getD (base+73) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [ports73.1]; omega)
      _ = [11,12,16] := by rw [pair73,third73]; rfl
  have selected73 := caps_phase73_sixteen_fourth_ports width rows hc base hb q73
  exact caps_phase72_eight_phase73_eighteen_excluded
    width rows hc base hb q72 selected73.1 selected73.2

#print axioms caps_phase72_eight_phase73_eighteen_excluded
#print axioms caps_phase69_one_five_excluded
end W20ScalarT240.Terminal69OneFiveClosed

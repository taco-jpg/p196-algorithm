import Lean
import P196.W20ScalarT240.Terminal73TwelveIncomingAlgebra
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.Terminal73TwelveNextPortsActual

namespace W20ScalarT240.Terminal73TwelveIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

elab "p196TwelveIncomingTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)

private abbrev take_value := p196TwelveIncomingTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

/-- Full accepted69 history and both SAME72 extensions are retained.
The old71 cut3 c, old72 cut3 d, fresh72 cut4 a4 and cut5 a5 are distinct. -/
structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (w x : Fin 19) (a4 a5 : Fin 2) : Prop where
  prior : Terminal69Third.ActualProfile rows base u z a b c d
  width5 : 5≤width
  wval : w.val=(Q rows base 72).getD 3 0
  xval : x.val=(Q rows base 72).getD 4 0
  a4cut : a4.val=highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4
  a5cut : a5.val=highCarryAt (Q rows base 72) (scalarCarry (base+72)) 5
  q72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w.val]
  q72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val]
  q73three : (Q rows base 73).take 3=[11,12,12]
  image4 : (Q rows base 73).take 3=
    (step 72 [7,13,8+9*c.val,w.val] a4.val).take 3
  image5 : (Q rows base 73).take 4=
    (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).take 4
  link72three : d.val=(w.val+a4.val)/10
  link72four : a4.val=(x.val+a5.val)/10
  fourth72 : w.val=4 ∨ w.val=13
  outgoing : Terminal73TwelveNextPorts.ActualProfile width rows base
  sameFourth : (Q rows base 73).getD 3 0=
    (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).getD 3 0
  four_inverse : (Q rows base 73).getD 3 0=4 →
    x.val=0 ∨ (w.val=13 ∧ x.val=9 ∧ a5.val=1)
  eight_inverse : (Q rows base 73).getD 3 0=8 → x.val=4 ∨ x.val=13

theorem caps_phase73_twelve_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ∃ w x : Fin 19, ∃ a4 a5 : Fin 2,
        IncomingProfile width rows base u z a b c d w x a4 a5 := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have ht72 : base+72<240 := by omega
  obtain ⟨u,z,a,b,c,d,prior⟩ :=
    Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) ht72)
  let w0 := (Q rows base 72).getD 3 0
  have raw72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w0] := by
    calc
      _ = (Q rows base 72).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports72.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5)
      _ = [7,13,8+9*c.val,w0] := by rw [prior.literal72]; rfl
  have wb : w0≤18 := ports72.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw72four]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w.val] := raw72four
  obtain ⟨a4,a4cut,out4⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have image4 : (Q rows base 73).take 3=
      (step 72 [7,13,8+9*c.val,w.val] a4.val).take 3 := by
    simpa only [q72four] using out4
  have model4 : (step 72 [7,13,8+9*c.val,w.val] a4.val).take 3=[11,12,12] :=
    image4.symm.trans entry
  have choices : w.val=4 ∨ w.val=13 := third_inverse c w a4 model4
  let x0 := (Q rows base 72).getD 4 0
  have raw72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x0] := by
    calc
      _ = (Q rows base 72).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [ports72.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [7,13,8+9*c.val,w.val,x0] := by rw [q72four]; rfl
  have xb : x0≤18 := ports72.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw72five]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val] := raw72five
  obtain ⟨a5,a5cut,out5⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have image5 : (Q rows base 73).take 4=
      (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).take 4 := by
    simpa only [q72five] using out5
  have rec3 := actual_cut width rows hc (base+72) ht72 3 hw4 _ q72four a4 a4cut
  change highCarryAt (Q rows base 72) (scalarCarry (base+72)) 3=
    (w.val+a4.val)/10 at rec3
  rw [←prior.dcut] at rec3
  have rec4 := actual_cut width rows hc (base+72) ht72 4 hw5 _ q72five a5 a5cut
  change highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4=
    (x.val+a5.val)/10 at rec4
  rw [←a4cut] at rec4
  have actualFourth := take_value _ _ 4 3 (by decide) image5
  have modelFourth :
      (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).getD 3 0=
      ((step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).take 4).getD 3 0 :=
    take_value _ _ 4 3 (by decide) rfl
  have sameFourth : (Q rows base 73).getD 3 0=
      (step 72 [7,13,8+9*c.val,w.val,x.val] a5.val).getD 3 0 :=
    actualFourth.trans modelFourth.symm
  have outgoing := Terminal73TwelveNextPorts.caps_phase73_twelve_next_profile
    width rows hc base hb entry
  have fourInverse : (Q rows base 73).getD 3 0=4 →
      x.val=0 ∨ (w.val=13 ∧ x.val=9 ∧ a5.val=1) := by
    intro hfour
    exact fourth_four_inverse c w x a5 choices (sameFourth.symm.trans hfour)
  have eightInverse : (Q rows base 73).getD 3 0=8 → x.val=4 ∨ x.val=13 := by
    intro height
    exact fourth_eight_inverse c w x a5 choices (sameFourth.symm.trans height)
  exact ⟨u,z,a,b,c,d,w,x,a4,a5,{
    prior := prior
    width5 := hw5
    wval := rfl
    xval := rfl
    a4cut := a4cut
    a5cut := a5cut
    q72four := q72four
    q72five := q72five
    q73three := entry
    image4 := image4
    image5 := image5
    link72three := rec3
    link72four := rec4
    fourth72 := choices
    outgoing := outgoing
    sameFourth := sameFourth
    four_inverse := fourInverse
    eight_inverse := eightInverse }⟩

theorem caps_phase73_twelve_four_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,4]) :
    (Q rows base 73).getD 4 0=0 ∧
    ((Q rows base 72).getD 4 0=0 ∨
      ((Q rows base 72).getD 3 0=13 ∧ (Q rows base 72).getD 4 0=9 ∧
       highCarryAt (Q rows base 72) (scalarCarry (base+72)) 5=1)) := by
  have entry3 : (Q rows base 73).take 3=[11,12,12] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using cropped
  obtain ⟨u,z,a,b,c,d,w,x,a4,a5,p⟩ :=
    caps_phase73_twelve_incoming_profile width rows hc base hb entry3
  have four : (Q rows base 73).getD 3 0=4 :=
    take_value _ _ 4 3 (by decide) entry
  have fifthZero := p.outgoing.four_fifth four
  have incoming := p.four_inverse four
  constructor
  · exact fifthZero
  · rcases incoming with zero | high
    · left
      exact p.xval.symm.trans zero
    · right
      exact ⟨p.wval.symm.trans high.1,p.xval.symm.trans high.2.1,
        p.a5cut.symm.trans high.2.2⟩

theorem caps_phase73_twelve_eight_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) :
    (Q rows base 72).getD 4 0=4 ∨ (Q rows base 72).getD 4 0=13 := by
  have entry3 : (Q rows base 73).take 3=[11,12,12] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using cropped
  obtain ⟨u,z,a,b,c,d,w,x,a4,a5,p⟩ :=
    caps_phase73_twelve_incoming_profile width rows hc base hb entry3
  have eight : (Q rows base 73).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) entry
  rcases p.eight_inverse eight with four | thirteen
  · exact Or.inl (p.xval.symm.trans four)
  · exact Or.inr (p.xval.symm.trans thirteen)

#print axioms caps_phase73_twelve_incoming_profile
#print axioms caps_phase73_twelve_four_incoming
#print axioms caps_phase73_twelve_eight_incoming
end W20ScalarT240.Terminal73TwelveIncoming

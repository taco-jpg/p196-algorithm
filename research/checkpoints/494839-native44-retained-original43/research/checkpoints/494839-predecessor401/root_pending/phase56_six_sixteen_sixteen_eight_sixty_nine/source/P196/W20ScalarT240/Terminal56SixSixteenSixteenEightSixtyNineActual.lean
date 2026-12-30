import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNineAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightTightActual
import P196.W20ScalarT240.Terminal65ThirteenNextActual
import P196.W20ScalarT240.Terminal69OneZeroZeroClosedActual
import P196.W20ScalarT240.Terminal69OneZeroNineClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNine
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196EightIncomingEdge
private abbrev actual_forward := p196EightIncomingForward
private abbrev actual_cut := p196EightIncomingCut
private abbrev take_value := p196EightIncomingTakeValue
private abbrev take_succ_getD := p196EightIncomingExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  prior : ∃ x : Fin 9, ∃ A B C D E : Fin 2,
    Terminal56SixSixteenSixteenEightTight.ActualProfile width rows base x A B C D E
  history65 : ∃ v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenNext.EightActualProfile rows base v A B C D
  zval : z.val=(rows.getD (base+65) []).getD 5 0
  q65 : (rows.getD (base+65) []).take 6=row65 z
  q66 : (rows.getD (base+66) []).take 6=row66 z a
  q67 : (rows.getD (base+67) []).take 6=row67 z a b
  q68 : (rows.getD (base+68) []).take 6=row68 z a b c
  q69 : (rows.getD (base+69) []).take 5=row69 z a b c d
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6
  cut67_five : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=
    cut67five z a b c
  cut68_five : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=
    cut68five z a b c d
  head69 : (rows.getD (base+69) []).take 3=[12,10,1]
  selected : Pair69 ((rows.getD (base+69) []).getD 3 0)
    ((rows.getD (base+69) []).getD 4 0)
  zero65_forces_one : z.val=0 → a.val=1
  one69_forces_corner : (rows.getD (base+69) []).getD 3 0=1 →
    z.val=2 ∧ a.val=1 ∧ c.val=1

theorem caps_phase56_six_sixteen_sixteen_eight_sixty_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ z : Fin 3, ∃ a b c d : Fin 2, ActualProfile width rows base z a b c d := by
  obtain ⟨x,A61,B62,C63,D64,E65,tight⟩ :=
    Terminal56SixSixteenSixteenEightTight.caps_phase56_six_sixteen_sixteen_eight_tight_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨j,A0,B0,C0,D0,E0,F0,G0,six⟩ := tight.prior
  obtain ⟨t54,m54,B54,A54,backward⟩ := six.prior
  obtain ⟨a0,b0,c0,d0,e0,f0,sixZero⟩ := backward.prior
  obtain ⟨A1,B1,C1,D1,E1,zeroProfile⟩ := sixZero.later65
  have retained65 : ∃ v : Fin 19, ∃ A B C D : Fin 2,
      Terminal65ThirteenNext.EightActualProfile rows base v A B C D := by
    have history := zeroProfile.later65.history
    unfold Terminal65ThirteenFourthPorts.History at history
    rcases history with first | second | third | fourth
    · have bad := first.1
      omega
    · have bad := second.1
      omega
    · have bad := third.1
      omega
    · exact fourth.2
  obtain ⟨v,A65,B66,C67,D68,history65⟩ := retained65
  have old67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=0 :=
    history65.trace.ccut.symm.trans history65.selected.2.1
  have old68 : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=1 :=
    history65.trace.dcut.symm.trans history65.selected.2.2.1
  have hw6 : 6≤width := by have hw9 := backward.width_nine; omega
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc (base+68) (by omega))
  have zbound : (rows.getD (base+65) []).getD 5 0≤2 := by
    have values := tight.sixth65
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    omega
  let z : Fin 3 := ⟨(rows.getD (base+65) []).getD 5 0,Nat.lt_succ_of_le zbound⟩
  have zval : z.val=(rows.getD (base+65) []).getD 5 0 := rfl
  have q65 : (rows.getD (base+65) []).take 6=row65 z := by
    rw [take_succ_getD _ 5 (by rw [ports65.1]; omega),six.q65]
    rfl
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+66) []).take 6=
    (step 65 ((rows.getD (base+65) []).take 6) a.val).take 6 at out65
  rw [q65] at out65
  have q66 : (rows.getD (base+66) []).take 6=row66 z a := out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+67) []).take 6=
    (step 66 ((rows.getD (base+66) []).take 6) b.val).take 6 at out66
  rw [q66] at out66
  have q67 : (rows.getD (base+67) []).take 6=row67 z a b := out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+68) []).take 6=
    (step 67 ((rows.getD (base+67) []).take 6) c.val).take 6 at out67
  rw [q67] at out67
  have q68 : (rows.getD (base+68) []).take 6=row68 z a b c := out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+69) []).take 5=
    (step 68 ((rows.getD (base+68) []).take 6) d.val).take 5 at out68
  rw [q68] at out68
  have q69 : (rows.getD (base+69) []).take 5=row69 z a b c d := out68
  have rec67five := actual_cut width rows hc (base+67) (by omega) 5 hw6 _ q67 c ccut
  have rec67four := highCarryAt_eq (rows.getD (base+67) [])
    (scalarCarry (base+67)) 4 (by rw [ports67.1]; omega)
  rw [take_value _ _ 6 4 (by decide) q67,rec67five] at rec67four
  have gate67 : ((row67 z a b).getD 4 0+cut67five z a b c)/10=0 :=
    rec67four.symm.trans old67
  have rec68five := actual_cut width rows hc (base+68) (by omega) 5 hw6 _ q68 d dcut
  have rec68four := highCarryAt_eq (rows.getD (base+68) [])
    (scalarCarry (base+68)) 4 (by rw [ports68.1]; omega)
  rw [take_value _ _ 6 4 (by decide) q68,rec68five] at rec68four
  have gate68 : ((row68 z a b c).getD 4 0+cut68five z a b c d)/10=1 :=
    rec68four.symm.trans old68
  have noZero : row69 z a b c d≠[12,10,1,0,0] := by
    intro bad
    exact Terminal69OneZeroZeroClosed.caps_phase69_one_zero_zero_excluded
      width rows hc base hb (q69.trans bad)
  have noNine : row69 z a b c d≠[12,10,1,0,9] := by
    intro bad
    exact Terminal69OneZeroNineClosed.caps_phase69_one_zero_nine_excluded
      width rows hc base hb (q69.trans bad)
  have chosen := small_transport z a b c d gate67 gate68 noZero noNine
  have crop69 : (rows.getD (base+69) []).take 3=(row69 z a b c d).take 3 := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)]
      using congrArg (List.take 3) q69
  have fourth69 := take_value _ _ 5 3 (by decide) q69
  have fifth69 := take_value _ _ 5 4 (by decide) q69
  refine ⟨z,a,b,c,d,{
    prior := ⟨x,A61,B62,C63,D64,E65,tight⟩
    history65 := ⟨v,A65,B66,C67,D68,history65⟩
    zval := zval
    q65 := q65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut67_five := rec67five
    cut68_five := rec68five
    head69 := crop69.trans chosen.1
    selected := ?_
    zero65_forces_one := chosen.2.2.1
    one69_forces_corner := ?_ }⟩
  · rw [fourth69,fifth69]
    exact chosen.2.1
  · intro one
    exact chosen.2.2.2 (fourth69.symm.trans one)

theorem caps_phase56_six_sixteen_sixteen_eight_sixty_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+69) []).take 3=[12,10,1] ∧
    Pair69 ((rows.getD (base+69) []).getD 3 0)
      ((rows.getD (base+69) []).getD 4 0) := by
  obtain ⟨z,a,b,c,d,p⟩ :=
    caps_phase56_six_sixteen_sixteen_eight_sixty_nine_profile
      width rows hc base hb h56 h16 hSixteen hEight
  exact ⟨p.head69,p.selected⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_sixty_nine_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_sixty_nine_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNine

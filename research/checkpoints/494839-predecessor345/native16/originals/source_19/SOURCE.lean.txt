import P196.W20ScalarT240.Terminal33NineFourFutureActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal33NineFourClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem moving36_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+36-1=base+35 ∧ (base+35+1)%240=base+36 ∧
    (base+36+1)%240=base+37 ∧
    clock (base+36-1)=0 ∧ advance (base+36-1)≠1 ∧
    clock (base+36)=1 ∧ advance (base+36)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem low35_exit (l : Nat) (hl : l≤1) :
    (norm [6,4,8,7,12,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> decide +kernel

theorem caps_phase36_nine_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q35 : (rows.getD (base+35) []).take 6=[6,4,8,7,12,9])
    (q36 : (rows.getD (base+36) []).take 6=[13,8,16,15,4,9])
    (h35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=0)
    (h36 : highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6=0)
    (h37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0) :
    False := by
  obtain ⟨prev,next35,next36,clockA,advanceA,clockB,advanceB⟩ := moving36_phases base hb
  have raw35 := actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide))
  have edgeA : edgeB width (base+36-1) (rows.getD (base+35) [])
      (rows.getD (base+36) [])=true := by
    simpa only [prev,next35] using raw35
  have raw36 := actual_edge width rows hc (base+36) (phase_lt base 36 hb (by decide))
  have edgeB' : edgeB width (base+36) (rows.getD (base+36) [])
      (rows.getD (base+37) [])=true := by
    simpa only [next36] using raw36
  have lowA : lowCarryAt (rows.getD (base+35) [])
      (leftLow (base+35) (cut (base+35))) 6=1 := by
    change (norm ((rows.getD (base+35) []).take 6)
      (leftLow (base+35) (cut (base+35)))).2=1
    rw [q35]
    exact low35_exit _ (leftLow_le_one _ _)
  have lowB : lowCarryAt (rows.getD (base+36) [])
      (leftLow (base+36) (cut (base+36))) 6=0 := by
    change (norm ((rows.getD (base+36) []).take 6)
      (leftLow (base+36) (cut (base+36)))).2=0
    rw [q36]
    exact Terminal33NineFourFuture.low36_exit _ (leftLow_le_one _ _)
  have ports36 := edge_ports width (base+36) _ _ edgeB'
  have value36 : (rows.getD (base+36) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q36
  have prevB : highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5=9 := by
    rw [highDigitAt_eq _ _ 5
      (by rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)]
    change ((rows.getD (base+36) []).getD 5 0+
      highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6)%10=9
    rw [value36,h36]
  exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+36)
    (rows.getD (base+35) []) (rows.getD (base+36) []) (rows.getD (base+37) [])
    edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw6
    (by simpa only [prev] using lowA) (by simpa only [prev] using h35)
    lowB h36 (by simpa only [next36] using h37) prevB

/-- The retained same-row transport supplies both source prefixes and all
three actual carries required by the moving36 low-dead endpoint. -/
theorem caps_phase33_nine_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]) : False := by
  have prior := Terminal33NineFourFuture.caps_phase33_nine_four_profile
    width rows hc base hb hw6 entry
  obtain ⟨a,b,c,d,e,f,g,h,j,transported⟩ := prior.transport
  obtain ⟨_a0,_b1,_c0,_q34,q35,q36,_branches⟩ := transported.selected
  exact caps_phase36_nine_low_dead_excluded width rows hc base hb hw6
    q35 q36 prior.cut35 prior.route.1 prior.route.2.1

/-- The original caller retains its explicit return-seven and seventh25=14
premises. Width is supplied by the complete existing original-row profile. -/
theorem caps_original_seven_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7)
    (hseven25 : (rows.getD (base+25) []).getD 6 0=14) : False := by
  obtain ⟨hw,prior⟩ := Terminal17ReturnSevenFourteen.caps_original_seven_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 hseven25
  exact caps_phase33_nine_four_excluded width rows hc base hb
    (Nat.le_trans (by decide : 6≤11) hw) prior.q33

#print axioms low35_exit
#print axioms caps_phase36_nine_low_dead_excluded
#print axioms caps_phase33_nine_four_excluded
#print axioms caps_original_seven_fourteen_excluded
end W20ScalarT240.Terminal33NineFourClosed

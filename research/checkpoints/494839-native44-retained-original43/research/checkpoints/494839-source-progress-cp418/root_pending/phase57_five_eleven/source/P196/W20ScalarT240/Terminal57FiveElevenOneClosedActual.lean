import P196.W20ScalarT240.Terminal57FiveElevenOneClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveElevenIncomingActual
import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal57FiveElevenOneClosed
open ColumnNormalization Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenIncomingEdge
private abbrev take_value := p196ElevenIncomingValue

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

/-- Reuse the complete incoming54 witness. The two actual depth6
high cuts stay separate until the algebra forces the source cut to zero. -/
theorem caps_phase55_fourteen_ten_one_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 6=[7,6,7,14,10,1])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    False := by
  obtain ⟨j,x,p,y,a,incoming⟩ :=
    caps_phase57_five_incoming54_profile width rows hc base hb hfive
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have fourth : (image55 j x.val p.val y.val a.val).getD 3 0=14 :=
    (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 3 (by decide) entry55)
  have fifth : (image55 j x.val p.val y.val a.val).getD 4 0=10 :=
    (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 4 (by decide) entry55)
  have sixth : (image55 j x.val p.val y.val a.val).getD 5 0=1 :=
    (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 5 (by decide) entry55)
  have forced := incoming_one j x.val p.val y.val a.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ a.isLt) fourth fifth sixth
  have fifth54 : (rows.getD (base+54) []).getD 4 0=11 :=
    incoming.pval.symm.trans forced.1
  have sixth54 : (rows.getD (base+54) []).getD 5 0=9 :=
    incoming.yval.symm.trans forced.2.1
  have source_cut : highCarryAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 6=0 := incoming.acut.symm.trans forced.2.2
  have edge54 := phase_edge width rows hc base hb 54 (by decide)
  have ports54 := edge_ports width (base+54) _ _ edge54
  have i4 : 4<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have i5 : 5<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have low4bound := ports54.2.2.2.1 4
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=1 := by
    have link := lowCarryAt_succ (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 4 i4
    rw [fifth54] at link
    omega
  have low6 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6=1 := by
    calc
      _ = ((rows.getD (base+54) []).getD 5 0+
          lowCarryAt (rows.getD (base+54) [])
            (leftLow (base+54) (cut (base+54))) 5)/10 :=
        lowCarryAt_succ _ _ 5 i5
      _ = 1 := by rw [sixth54,low5]
  have previous : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 5=9 := by
    calc
      _ = ((rows.getD (base+54) []).getD 5 0+
          highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6)%10 :=
        highDigitAt_eq _ _ 5 i5
      _ = 9 := by rw [sixth54,source_cut]
  have before : base+54-1=base+53 := by omega
  have edge53 : edgeB width (base+54-1) (rows.getD (base+53) [])
      (rows.getD (base+54) [])=true := by
    simpa only [before] using phase_edge width rows hc base hb 53 (by decide)
  have next : (base+54+1)%240=base+55 := by omega
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edge53 edge54
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw6 low6 source_cut
    (by simpa only [next] using cut55) previous

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (m y z : Fin 19) (a b : Fin 2) : Prop where
  prior : Terminal57FiveElevenIncoming.ActualProfile rows base m y z a b
  earlier54 : ∃ j : Fin 3, ∃ x p v : Fin 19, ∃ e : Fin 2,
    Incoming54Profile rows base j x p v e
  remaining : (m.val=9 ∧ y.val=10 ∧
      ((z.val=11 ∧ a.val=0) ∨ (z.val=15 ∧ a.val=1))) ∨
    (m.val=14 ∧ y.val=10 ∧ z.val=5 ∧ a.val=1)

/-- The original eleven57 caller loses the actual55 sixth1 arm while
retaining its full earlier54, incoming55/56, and later57 histories. -/
theorem caps_phase57_five_eleven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    ∃ m y z : Fin 19, ∃ a b : Fin 2, ActualProfile rows base m y z a b := by
  obtain ⟨m,y,z,a,b,p⟩ := Terminal57FiveElevenIncoming.caps_phase57_five_eleven_incoming_profile
    width rows hc base hb hfive heleven
  have notone : z.val≠1 := by
    intro one
    have forced := Terminal57FiveElevenIncoming.one_forces_cut_zero
      _ _ _ _ _ p.selection one
    have yten : y.val=10 := p.yval.trans p.fifth55
    have entry55 : (rows.getD (base+55) []).take 6=[7,6,7,14,10,1] := by
      simpa only [forced.1,yten,one] using p.q55
    exact caps_phase55_fourteen_ten_one_zero_excluded width rows hc base hb hfive entry55
      (p.acut.symm.trans forced.2.1)
  have remaining : (m.val=9 ∧ y.val=10 ∧
        ((z.val=11 ∧ a.val=0) ∨ (z.val=15 ∧ a.val=1))) ∨
      (m.val=14 ∧ y.val=10 ∧ z.val=5 ∧ a.val=1) := by
    have selected := p.selection
    simp only [Terminal57FiveElevenIncoming.Selection] at selected
    omega
  exact ⟨m,y,z,a,b,{
    prior := p
    earlier54 := caps_phase57_five_incoming54_profile width rows hc base hb hfive
    remaining := remaining }⟩

theorem caps_phase57_five_eleven_source55_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    (rows.getD (base+55) []).take 6∈
      [[7,6,7,9,10,11],[7,6,7,9,10,15],[7,6,7,14,10,5]] := by
  obtain ⟨m,y,z,a,b,p⟩ := caps_phase57_five_eleven_refined_profile
    width rows hc base hb hfive heleven
  rw [p.prior.q55]
  rcases p.remaining with ⟨m9,y10,eleven | fifteen⟩ | ⟨m14,y10,z5,_⟩
  · simpa only [m9,y10,eleven.1] using
      (show [7,6,7,9,10,11]∈
        [[7,6,7,9,10,11],[7,6,7,9,10,15],[7,6,7,14,10,5]] from by decide)
  · simpa only [m9,y10,fifteen.1] using
      (show [7,6,7,9,10,15]∈
        [[7,6,7,9,10,11],[7,6,7,9,10,15],[7,6,7,14,10,5]] from by decide)
  · simpa only [m14,y10,z5] using
      (show [7,6,7,14,10,5]∈
        [[7,6,7,9,10,11],[7,6,7,9,10,15],[7,6,7,14,10,5]] from by decide)

#print axioms caps_phase55_fourteen_ten_one_zero_excluded
#print axioms caps_phase57_five_eleven_refined_profile
#print axioms caps_phase57_five_eleven_source55_prefixes
end W20ScalarT240.Terminal57FiveElevenOneClosed

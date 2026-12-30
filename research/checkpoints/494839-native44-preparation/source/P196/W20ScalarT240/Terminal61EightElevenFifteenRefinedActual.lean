import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenRefinedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal61EightElevenFifteenRefined
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196ElevenFifteenRefinedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196ElevenFifteenRefinedEdge

elab "p196ElevenFifteenRefinedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196ElevenFifteenRefinedValue

theorem caps_phase64_thirteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q64 : (Q rows base 64).take 5=[15,9,3,13,9])
    (cut64 : H rows base 64 5=0) (cut65 : H rows base 65 4=0) : False := by
  have hw5 := caps_width_five width rows hc
  have before : base+64-1=base+63 := by omega
  have next63 : (base+63+1)%240=base+64 := by omega
  have next64 : (base+64+1)%240=base+65 := by omega
  have edge63 := actual_edge width rows hc (base+63)
    (by omega)
  have edge64 := actual_edge width rows hc (base+64)
    (by omega)
  rw [next63] at edge63
  rw [next64] at edge64
  have ports64 := edge_ports width (base+64) _ _ edge64
  have lowBound : leftLow (base+64) (cut (base+64))≤1 := by
    simpa only [lowCarryAt_zero] using ports64.2.2.2.1 0
  have low64 : lowCarryAt (Q rows base 64)
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    change (norm ((Q rows base 64).take 5)
      (leftLow (base+64) (cut (base+64)))).2=1
    rw [q64]
    exact low64_thirteen _ lowBound
  have index4 : 4<(Q rows base 64).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have value4 : (Q rows base 64).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q64
  have previous : highDigitAt (Q rows base 64) (scalarCarry (base+64)) (5-1)=9 := by
    change highDigitAt (Q rows base 64) (scalarCarry (base+64)) 4=9
    rw [highDigitAt_eq _ _ 4 index4,value4]
    change (9+H rows base 64 5)%10=9
    rw [cut64]
  have edgeA : edgeB width (base+64-1) (Q rows base 63) (Q rows base 64)=true := by
    simpa only [before] using edge63
  have clockA : clock (base+64-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+64-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have target : highCarryAt (Q rows base 65)
      (scalarCarry ((base+64+1)%240)) (5-1)=0 := by
    simpa only [next64] using cut65
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (Q rows base 63) (Q rows base 64) (Q rows base 65)
    edgeA edge64 clockA advanceA clockB advanceB 5 (by decide)
    hw5 low64 cut64 target previous

theorem caps_phase63_seven_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q63 : (Q rows base 63).take 5=[7,14,11,5,9])
    (q64 : (Q rows base 64).take 5=[15,9,3,12,9])
    (cut63 : H rows base 63 5=1) (cut64 : H rows base 64 5=1)
    (cut65 : H rows base 65 4=1) : False := by
  have hw5 := caps_width_five width rows hc
  have before : base+64-1=base+63 := by omega
  have next63 : (base+63+1)%240=base+64 := by omega
  have next64 : (base+64+1)%240=base+65 := by omega
  have edge63 := actual_edge width rows hc (base+63) (by omega)
  have edge64 := actual_edge width rows hc (base+64) (by omega)
  rw [next63] at edge63
  rw [next64] at edge64
  have ports63 := edge_ports width (base+63) _ _ edge63
  have ports64 := edge_ports width (base+64) _ _ edge64
  have lowBound63 : leftLow (base+63) (cut (base+63))≤1 := by
    simpa only [lowCarryAt_zero] using ports63.2.2.2.1 0
  have lowBound64 : leftLow (base+64) (cut (base+64))≤1 := by
    simpa only [lowCarryAt_zero] using ports64.2.2.2.1 0
  have low63zero : lowCarryAt (Q rows base 63)
      (leftLow (base+63) (cut (base+63))) 5=0 := by
    change (norm ((Q rows base 63).take 5)
      (leftLow (base+63) (cut (base+63)))).2=0
    rw [q63]
    exact low63 _ lowBound63
  have low64one : lowCarryAt (Q rows base 64)
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    change (norm ((Q rows base 64).take 5)
      (leftLow (base+64) (cut (base+64)))).2=1
    rw [q64]
    exact low64_twelve _ lowBound64
  have index4 : 4<(Q rows base 64).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have value4 : (Q rows base 64).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q64
  have previous : highDigitAt (Q rows base 64) (scalarCarry (base+64)) (5-1)=0 := by
    change highDigitAt (Q rows base 64) (scalarCarry (base+64)) 4=0
    rw [highDigitAt_eq _ _ 4 index4,value4]
    change (9+H rows base 64 5)%10=0
    rw [cut64]
  have edgeA : edgeB width (base+64-1) (Q rows base 63) (Q rows base 64)=true := by
    simpa only [before] using edge63
  have clockA : clock (base+64-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+64-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have lowA : lowCarryAt (Q rows base 63)
      (leftLow (base+64-1) (cut (base+64-1))) 5=0 := by
    simpa only [before] using low63zero
  have highA : highCarryAt (Q rows base 63) (scalarCarry (base+64-1)) 5=1 := by
    simpa only [before] using cut63
  have highC : highCarryAt (Q rows base 65)
      (scalarCarry ((base+64+1)%240)) (5-1)=1 := by
    simpa only [next64] using cut65
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+64)
    (Q rows base 63) (Q rows base 64) (Q rows base 65)
    edgeA edge64 clockA advanceA clockB advanceB 5 (by decide)
    hw5 lowA highA low64one cut64 highC previous

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteen.ActualProfile width rows base x a b c d e
  refined : RefinedResult x.val a b c d e

theorem caps_phase57_thirteen_eleven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile width rows base x a b c d e := by
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    Terminal61EightElevenFifteen.caps_phase57_thirteen_eleven_future_profile
      width rows hc base hb hfive hthirteen heleven
  have seven : x.val=7 → d.val=1 → e.val=0 := by
    intro hx hd
    have selected := seven_conditions x.val a b c d e p.selected hx
    have aa : a=(1 : Fin 2) := Fin.ext selected.1
    have q63 : (Q rows base 63).take 5=[7,14,11,5,9] := by
      have q := p.q63
      rw [hx,aa] at q
      exact q.trans (seven_row63 b)
    have q64 : (Q rows base 64).take 5=[15,9,3,12,9] :=
      p.q64.trans selected.2.2.1
    have hc63 : H rows base 63 5=1 := p.ccut.symm.trans selected.2.1
    have hc64 : H rows base 64 5=1 := p.dcut.symm.trans hd
    by_cases he0 : e.val=0
    · exact he0
    · exfalso
      have he : e.val=1 := by have eb := e.isLt; omega
      have hc65 : H rows base 65 4=1 := p.ecut.symm.trans he
      exact caps_phase63_seven_nine_high_excluded
        width rows hc base hb q63 q64 hc63 hc64 hc65
  have three : row65 x.val a b c d=[5,13,7,3] → e.val=1 := by
    intro hq
    have selected := seven_three_conditions x.val a b c d e p.selected hq
    have q64 : (Q rows base 64).take 5=[15,9,3,13,9] :=
      p.q64.trans selected.2.2
    have hc64 : H rows base 64 5=0 := p.dcut.symm.trans selected.2.1
    by_cases he1 : e.val=1
    · exact he1
    · exfalso
      have he : e.val=0 := by have eb := e.isLt; omega
      have hc65 : H rows base 65 4=0 := p.ecut.symm.trans he
      exact caps_phase64_thirteen_nine_zero_excluded width rows hc base hb q64 hc64 hc65
  exact ⟨x,a,b,c,d,e,{prior := p,refined := ⟨p.selected,seven,three⟩}⟩

theorem caps_phase57_thirteen_eleven_seven_three_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) :
    H rows base 65 4=1 := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_phase57_thirteen_eleven_refined_profile
    width rows hc base hb hfive hthirteen heleven
  have q : row65 x.val a b c d=[5,13,7,3] := p.prior.q65.symm.trans entry65
  exact p.prior.ecut.symm.trans (p.refined.2.2 q)

#print axioms caps_phase64_thirteen_nine_zero_excluded
#print axioms caps_phase63_seven_nine_high_excluded
#print axioms caps_phase57_thirteen_eleven_refined_profile
#print axioms caps_phase57_thirteen_eleven_seven_three_cut_one
end W20ScalarT240.Terminal61EightElevenFifteenRefined

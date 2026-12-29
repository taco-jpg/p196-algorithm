import P196.W20ScalarT240.Terminal57NineEqualCarryReturnActual
import P196.W20ScalarT240.Terminal57NineZeroReturnActual
import P196.W20ScalarT240.Terminal57SevenFiveNineReturnActual

namespace W20ScalarT240.Terminal55SevenNineEqualFive
open ColumnNormalization Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def Selected (v u b : Nat) : Prop :=
  (v,u,b)∈[(3,5,0),(7,4,0),(3,12,1),(7,14,1),(7,16,1)]

theorem filter_selected (v u beta gamma : Nat)
    (full : Terminal55SevenNineForward.Selected v u beta gamma) (heq : beta=gamma)
    (h33 : ¬(v=3 ∧ u=3)) (h75 : ¬(v=7 ∧ u=5)) (h72 : ¬(v=7 ∧ u=2 ∧ beta=0))
    (hfour : ∀ i : Fin 4, v=sourceV i → u=sourceU i → beta=(inlet i).val → False) :
    Selected v u beta := by
  have h0 : ¬(v=7 ∧ u=3 ∧ beta=0) := fun h => hfour 0 h.1 h.2.1 h.2.2
  have h1 : ¬(v=3 ∧ u=11 ∧ beta=1) := fun h => hfour 1 h.1 h.2.1 h.2.2
  have h2 : ¬(v=3 ∧ u=10 ∧ beta=1) := fun h => hfour 2 h.1 h.2.1 h.2.2
  have h3 : ¬(v=7 ∧ u=18 ∧ beta=1) := fun h => hfour 3 h.1 h.2.1 h.2.2
  simp [Terminal55SevenNineForward.Selected] at full
  rcases full with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp_all [Selected]

theorem caps_phase57_five_incoming_nine_equal_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) :
    Selected ((rows.getD (base+56) []).getD 4 0) ((rows.getD (base+56) []).getD 5 0)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7) := by
  have full := Terminal55SevenNineForward.caps_phase57_five_high_incoming_nine_forward_values
    width rows hc base hb hfive hhigh hs
  apply filter_selected _ _ _ _ full heq
  · intro h
    exact Terminal57NineZeroReturn.caps_phase57_five_incoming_three_three_nine_excluded
      width rows hc base hb hfive hhigh h.1 h.2 hs
  · intro h
    exact Terminal57SevenFiveNineReturn.caps_phase57_five_incoming_seven_five_nine_excluded
      width rows hc base hb hfive hhigh h.1 h.2 hs
  · intro h
    exact Terminal57NineZeroReturn.caps_phase57_five_incoming_seven_two_nine_zero_excluded
      width rows hc base hb hfive hhigh h.1 h.2.1 hs h.2.2 (heq.symm.trans h.2.2)
  · intro i hv hu port
    exact caps_phase57_five_incoming_nine_equal_four_excluded
      width rows hc base hb i hfive hhigh hv hu hs port (heq.symm.trans port)

#print axioms filter_selected
#print axioms caps_phase57_five_incoming_nine_equal_five
end W20ScalarT240.Terminal55SevenNineEqualFive

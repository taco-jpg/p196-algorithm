import P196.W20ScalarT240.Terminal9FourFourteenClosed
import P196.W20ScalarT240.Terminal5TwelveTwoSixActual
import P196.W20ScalarT240.Terminal5TwelveFourteenSmallActual

namespace W20ScalarT240.Terminal5TwelveClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase5_7103912_two_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hm : m=2 ∨ m=6)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m]) : False := by
  have hw2 : 2≤width := by omega
  have hw4 : 4≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q17⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  exact Terminal5TwelveTwoSix.caps_phase5_7103912_two_six_excluded_of_selection
    width rows hc base hb hw m hm hentry
    (Terminal9FourFourteenClosed.caps_phase17_selection_of_head width rows hc base hb hw2 q17)

theorem caps_phase5_7103912_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m]) :
    m=3 ∨ m=4 ∨ (7≤m ∧ m≤9) := by
  have cover := Terminal5TwelveFourteenSmall.caps_phase5_7103912_sixth_profile
    width rows hc base hb hw m hentry
  rcases cover with h2 | h3 | h4 | bounds
  · exact (caps_phase5_7103912_two_six_excluded width rows hc base hb hw m (Or.inl h2) hentry).elim
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
  · by_cases h6 : m=6
    · exact (caps_phase5_7103912_two_six_excluded width rows hc base hb hw m (Or.inr h6) hentry).elim
    · exact Or.inr (Or.inr ⟨by omega,bounds.2⟩)

#print axioms caps_phase5_7103912_two_six_excluded
#print axioms caps_phase5_7103912_sixth_profile
end W20ScalarT240.Terminal5TwelveClosed

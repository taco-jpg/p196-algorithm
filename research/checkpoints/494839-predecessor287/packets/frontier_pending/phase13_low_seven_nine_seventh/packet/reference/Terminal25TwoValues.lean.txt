import P196.W20ScalarT240.Terminal25WidthBoundary
import P196.W20ScalarT240.Terminal28NineDualExcluded

namespace W20ScalarT240.Terminal25TwoValues
open ColumnNormalization Terminal25WidthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase25_eleven_coefficient_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hv : (rows.getD (base+25) []).getD 2 0=11) : False := by
  have q25 := caps_phase25_third_prefix width rows hc base hb
  rw [hv] at q25
  exact Terminal28NineDual.caps_phase25_eleven_excluded
    width rows hc base hb (caps_width_four width rows hc) q25

theorem caps_phase25_fifteen_coefficient_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hv : (rows.getD (base+25) []).getD 2 0=15) : False := by
  have hw4 := caps_width_four width rows hc
  have q25 := caps_phase25_third_prefix width rows hc base hb
  rw [hv] at q25
  obtain ⟨_c27,c28,_c29,_choices,_q27,q28,q29⟩ :=
    Terminal25OtherFourth.caps_phase25_fifteen_future width rows hc base hb hw4 q25
  exact Terminal28NineDual.caps_phase28_97189_return_eight_excluded
    width rows hc base hb hw4 q28 c28 q29

theorem caps_phase25_two_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).getD 2 0=10 ∨
    (rows.getD (base+25) []).getD 2 0=14 := by
  have cover := Terminal25TripleFuture.caps_phase25_third_cover width rows hc base hb
  rcases cover with h | h | h | h | h
  · exact Or.inl h
  · exact (caps_phase25_eleven_coefficient_excluded width rows hc base hb h).elim
  · exact Or.inr h
  · exact (caps_phase25_fifteen_coefficient_excluded width rows hc base hb h).elim
  · exact (caps_phase25_sixteen_coefficient_excluded width rows hc base hb h).elim

theorem caps_phase29_second_eleven_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).getD 1 0=11 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=1 := by
  have cover := caps_phase25_two_values width rows hc base hb
  have entry := Terminal25TripleFuture.caps_phase25_third_cut29_profile
    width rows hc base hb
  rcases cover with h | h
  all_goals rcases entry with p | p | p | p | p | p <;> omega

#print axioms caps_phase25_eleven_coefficient_excluded
#print axioms caps_phase25_fifteen_coefficient_excluded
#print axioms caps_phase25_two_values
#print axioms caps_phase29_second_eleven_cut_one
end W20ScalarT240.Terminal25TwoValues

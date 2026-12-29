import P196.W20ScalarT240.Terminal61FourteenEightFourClosedActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenNineClosedActual

namespace W20ScalarT240.Terminal61FourteenEightRefined
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- Generic actual61/65 consequence, independent of the original55 seventh value. -/
theorem profile_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (p : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D) :
    (rows.getD (base+65) []).getD 4 0∈[6,7,8] := by
  have notFour : (rows.getD (base+65) []).getD 4 0≠4 := by
    intro h
    exact Terminal61FourteenEightFourClosed.profile_four_excluded
      width rows hc base hb w x a b c d k u D p h
  have noNine :=
    Terminal65ThirteenEightTenNineClosed.caps_phase65_thirteen_eight_ten_no_nine_values
      width rows hc base hb p.q65four
  have lower : 4≤(rows.getD (base+65) []).getD 4 0 := by
    have image := p.fifth65
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at noNine ⊢
  omega

#print axioms profile_fifth_values
end W20ScalarT240.Terminal61FourteenEightRefined

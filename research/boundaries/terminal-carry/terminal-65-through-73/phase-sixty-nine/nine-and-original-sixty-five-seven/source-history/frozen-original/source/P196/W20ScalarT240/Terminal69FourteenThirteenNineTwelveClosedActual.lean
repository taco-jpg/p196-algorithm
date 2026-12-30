import P196.W20ScalarT240.Terminal69FourteenThirteenNineNextActual
import P196.W20ScalarT240.Terminal73TwelveEightTailClosedActual

namespace W20ScalarT240.Terminal69FourteenThirteenNineTwelveClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (v : Fin 10) (a b c d : Fin 2)
    (prior : Terminal69FourteenThirteenNineNext.ActualProfile width rows base v a b c d) :
    False := by
  exact Terminal73TwelveEightTailClosed.caps_phase73_twelve_excluded
    width rows hc base hb prior.prior.q73three

theorem caps_phase69_fourteen_thirteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,14,13,9]) : False := by
  obtain ⟨v,a,b,c,d,prior⟩ :=
    Terminal69FourteenThirteenNineNext.caps_phase69_fourteen_thirteen_nine_next_profile
      width rows hc base hb entry
  exact profile_excluded width rows hc base hb v a b c d prior

#print axioms profile_excluded
#print axioms caps_phase69_fourteen_thirteen_nine_excluded
end W20ScalarT240.Terminal69FourteenThirteenNineTwelveClosed

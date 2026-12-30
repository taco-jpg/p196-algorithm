import P196.W20ScalarT240.Terminal21ThirteenLowFourthActual

namespace W20ScalarT240.Terminal21ThirteenLowFourth
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_four_or_nine_cut22_zero
    (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Profile v a b c d q22 q23 q24 q25) (hv : v=4 ∨ v=9) : b=0 := by
  rcases p.2.2.2 with p | p | p | p | p
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h | h <;> omega

theorem caps_low11_high13_cut22_zero_of_four_or_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+21) []).getD 3 0=4 ∨
      (rows.getD (base+21) []).getD 3 0=9) :
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4=0 := by
  have p := caps_low11_high13_fourth_profile width rows hc base hb k11 hentry h13one
  exact profile_four_or_nine_cut22_zero _ _ _ _ _ _ _ _ _ p.1 hv

#print axioms profile_four_or_nine_cut22_zero
#print axioms caps_low11_high13_cut22_zero_of_four_or_nine
end W20ScalarT240.Terminal21ThirteenLowFourth

import Std
namespace W20ScalarT240.Terminal20ThreeThreeEarlierTail
set_option autoImplicit false
set_option Elab.async false

private theorem phase16_five_fourteen_to_six (s z c : Nat)
    (hs : s=5 ∨ s=14) (hz : z≤18) (hc : c≤1)
    (he : (z+s/10)%10+(s+(z+c)/10)%10=6) : z=1 ∨ z=10 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase17_zero_fourth_pairs (z c R : Nat)
    (hz : z≤18) (hc : c≤1) (hR : R=8 ∨ R=17)
    (zero : (z+c)/10=0)
    (he : z%10+(z+c)%10=R) :
    (z=4 ∧ c=0 ∧ R=8) ∨ (z=8 ∧ c=1 ∧ R=17) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hR with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase16_one_ten_to_four_eight (s z c U : Nat)
    (hs : s=1 ∨ s=10) (hz : z≤18) (hc : c≤1)
    (hU : U=4 ∨ U=8)
    (he : (z+s/10)%10+(s+(z+c)/10)%10=U) :
    (U=4 ∧ (z=3 ∨ z=12)) ∨ (U=8 ∧ (z=7 ∨ z=16)) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases hU with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase17_high_three_twelve_lowzero (z c U : Nat)
    (hz : z≤18) (hc : c≤1) (hU : U=3 ∨ U=12)
    (one : (z+c)/10=1)
    (he : z%10+(z+c)%10=U) :
    (z=11 ∧ c=1 ∧ U=3) ∨ (z=16 ∧ c=0 ∧ U=12) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hU with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

#print axioms phase16_five_fourteen_to_six
#print axioms phase17_zero_fourth_pairs
#print axioms phase16_one_ten_to_four_eight
#print axioms phase17_high_three_twelve_lowzero
#eval Lean.versionString
end W20ScalarT240.Terminal20ThreeThreeEarlierTail

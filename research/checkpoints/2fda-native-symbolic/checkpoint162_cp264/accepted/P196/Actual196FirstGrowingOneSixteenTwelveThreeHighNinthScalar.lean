import P196.Agent104P620Witness.PrefixInverse

/-!
Two bounded carry implications used by the SAME I8=3 history.
The complete actual attachment retains the original witnesses and all other arms.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem two_reverse_ones_force_large_source
    (i h r s : Nat) (hr : r<2) (hs : s<2)
    (hIback : carry i r=1) (hHback : carry h s=1)
    (hIH : h=lowDigit i 1+lowDigit i r) :
    14≤i := by
  by_cases hi : 14≤i
  · exact hi
  · have hi9 : 9≤i := by
      unfold carry at hIback
      omega
    have hicases : i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
    have hrcases : r=0 ∨ r=1 := by omega
    have hscases : s=0 ∨ s=1 := by omega
    rcases hicases with rfl | rfl | rfl | rfl | rfl <;>
      rcases hrcases with rfl | rfl <;> rcases hscases with rfl | rfl <;>
      simp_all [carry,lowDigit]
    all_goals omega

theorem eleven_thirteen_lower_zero_output_small
    (i h r : Nat) (hi : 11≤i) (hi13 : i≤13) (hr : r<2)
    (hIH : h=lowDigit i 0+lowDigit i r) :
    h<10 := by
  have hicases : i=11 ∨ i=12 ∨ i=13 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  rcases hicases with rfl | rfl | rfl <;>
    rcases hrcases with rfl | rfl <;> simp_all [lowDigit]
  all_goals omega

end Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.two_reverse_ones_force_large_source
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.eleven_thirteen_lower_zero_output_small

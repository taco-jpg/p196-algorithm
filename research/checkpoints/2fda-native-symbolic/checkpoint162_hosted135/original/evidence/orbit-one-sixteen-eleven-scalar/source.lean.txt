import P196.Agent104P620Witness.PrefixInverse

/-!
Three scalar implications for the v=1, I6=16, I7=11 continuation.
The actual predecessor maps and the SAME original successor are supplied by
separate consumers. No actual occurrence or first-hit condition is inferred.
-/
namespace Actual196FirstGrowingOneSixteenElevenScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem eleven_source_reverse_one
    (h g ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit 11 1+lowDigit 11 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1) :
    h=4 ∧ ir=1 := by
  have hh : h=3+ir := by
    unfold lowDigit at hIH
    omega
  have hg : g=7+2*ir+hr := by
    unfold lowDigit at hHG
    omega
  have hb := hGback
  unfold carry at hb
  have hir1 : ir=1 := by omega
  exact ⟨by omega,hir1⟩

theorem eleven_small_next_output
    (i h ir : Nat) (hi : i≤11) (hir : ir<2)
    (hback : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir) :
    h≤4 := by
  have hb := hback
  unfold carry at hb
  have hilo : 9≤i := by omega
  by_cases hnine : i=9
  · have hir1 : ir=1 := by omega
    have hh : h=0 := by
      simpa only [hnine,hir1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
    omega
  · have hiten : 10≤i := by omega
    unfold lowDigit at hIH
    omega

theorem small_zero_lower_nine
    (h g hr gr : Nat) (hh : h≤4)
    (hhr : hr<2) (hgr : gr<2)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGback : carry g gr=1) :
    g=9 := by
  have hg : g=2*h+hr := by
    unfold lowDigit at hHG
    omega
  have hg9 : g≤9 := by omega
  have hb := hGback
  unfold carry at hb
  omega

end Actual196FirstGrowingOneSixteenElevenScalar

#print axioms Actual196FirstGrowingOneSixteenElevenScalar.eleven_source_reverse_one
#print axioms Actual196FirstGrowingOneSixteenElevenScalar.eleven_small_next_output
#print axioms Actual196FirstGrowingOneSixteenElevenScalar.small_zero_lower_nine

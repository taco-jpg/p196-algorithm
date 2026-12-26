import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A genuine growing folded transition cannot begin5,2.
The delayed second-column contribution is4 or5; no stronger bound is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem growing_five_two_impossible
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 2 ≤ V)
    (hg : carry v V = 1)
    (h0 : nextColumns v V 0 = 5)
    (h1 : nextColumns v V 1 = 2) :
    False := by
  have hi1 : 1 < V := by omega
  have hb0 := hv.2.2.1 0 hv.1
  have hh1 := carry_bounded v V hv.2.2.1 (V - 1) (Nat.sub_le _ _)
  have he0 := next_column_overflow_outer v V hv.1 hg
  rw [h0] at he0
  have ht0 : (v 0 + carry v (V - 1)) / 10 = 1 := by
    have h := (folded_carry_transition v V 0 hv.1 hv.2.2.2.1).2
    simpa only [Nat.sub_zero, hg] using h.symm
  have hv0 : v 0 = 14 := by omega
  have hd0 :
      extended v V (V - 1) = (14 + carry v (V - 1)) % 10 := by
    have h := folded_delay_update v V 0 hv.1 hv.2.2.2.1
    simpa only [Nat.zero_add, Nat.sub_zero, hv0] using h
  have he1 :
      (v 1 + carry v 1) % 10 + (14 + carry v (V - 1)) % 10 = 2 := by
    have h := (folded_emission_overflow v V 1 hi1 hg).symm.trans h1
    simpa only [hd0] using h
  omega

#print axioms growing_five_two_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The SAME E5=18/C-reverse6=0 history forces the next reflected R carry,
and hence the original B sixth column17. No older incoming history is used. -/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem active_seventh (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 6) :
    i < L := by omega

private theorem eighteen_delayed_lower (a z : Nat) (hz : z ≤ 1) :
    8 ≤ (a + 1) % 10 + (18 + z) % 10 := by
  have hCases : z = 0 ∨ z = 1 := by omega
  rcases hCases with rfl | rfl <;>
    simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] <;> omega

private theorem large_reverse_one (r z : Nat)
    (hr : 16 ≤ r) (hu : r ≤ 18) (hz : z ≤ 1) : (r + z) / 10 = 1 := by omega

/-- Complete original maps attach the reflected R carry and B5=17 to the SAME rows. -/
theorem physical_eighteen_to_seventeen
    (e c r b : Nat → Nat) (M C : Nat)
    (hM : 7 ≤ M) (hMC : M + 1 = C)
    (he : Admissible M e) (hc : Admissible C c) (hr : Admissible C r)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hFlatR : carry r C = 0)
    (hE5 : e 5 = 18) (hEL6 : carry e 6 = 1)
    (hCL6 : carry c 6 = 0) (hCB6 : carry c (C - 6) = 0)
    (hR5 : r 5 = 18) (hRL5 : carry r 5 = 0)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i)
    (hRB : ∀ i, i < C → nextColumns r C i = b i) :
    8 ≤ c 6 ∧ 16 ≤ r 6 ∧ carry r (C - 6) = 1 ∧ b 5 = 17 := by
  have hC : 7 ≤ C := by omega
  have hM5 := active_seventh M 5 hM (by decide)
  have hM6 := active_seventh M 6 hM (by decide)
  have hC5 := active_seventh C 5 hC (by decide)
  have hC6 := active_seventh C 6 hC (by decide)
  have hEBit := carry_bounded e M he.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hED6 : extended e M (M - 6) = (18 + carry e (M - 6)) % 10 := by
    simpa only [hE5, Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update e M 5 hM5 he.2.2.2.1
  have hEC6 : c 6 = (e 6 + 1) % 10 + (18 + carry e (M - 6)) % 10 := by
    simpa only [hEC 6 hC6, hEL6, hED6] using
      folded_emission_overflow e M 6 hM6 hGrowE
  have hC6Lower : 8 ≤ c 6 := by
    rw [hEC6]
    exact eighteen_delayed_lower _ _ hEBit
  have hCReverse : 0 = (c 6 + carry c (C - 7)) / 10 := by
    simpa only [hCB6, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition c C 6 hC6 hc.2.2.2.1).2
  have hCSumLt : c 6 + carry c (C - 7) < 10 := by omega
  have hC6Lt : c 6 < 10 := by omega
  have hCR6 : r 6 = c 6 + (c 6 + carry c (C - 7)) := by
    simpa only [hCR 6 hC6, hCL6, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd,
      Nat.mod_eq_of_lt hC6Lt, Nat.mod_eq_of_lt hCSumLt] using
      folded_emission_no_overflow c C 6 hC6 hc.2.2.2.1 hFlatC
  have hR6Lower : 16 ≤ r 6 := by omega
  have hRInner := carry_bounded r C hr.2.2.1 (C - 7) (Nat.sub_le C 7)
  have hRReverse : carry r (C - 6) = (r 6 + carry r (C - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition r C 6 hC6 hr.2.2.2.1).2
  have hRB6 : carry r (C - 6) = 1 :=
    hRReverse.trans (large_reverse_one _ _ hR6Lower (hr.2.2.1 6 hC6) hRInner)
  have hB5 : b 5 = 17 := by
    simpa only [hRB 5 hC5, hR5, hRL5, hRB6,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_no_overflow r C 5 hC5 hr.2.2.2.1 hFlatR
  exact ⟨hC6Lower, hR6Lower, hRB6, hB5⟩

#print axioms physical_eighteen_to_seventeen
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen

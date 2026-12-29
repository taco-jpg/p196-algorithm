import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The fixed F5=8 and reflectedF6=1 ports propagate through the SAME F/E/C/R maps. -/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem active_sixth (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

private theorem eighteen_reverse_one (b : Nat) (hb : b ≤ 1) :
    (18 + b) / 10 = 1 := by omega

private theorem nine_reverse_zero (b : Nat) (h : 0 = (9 + b) / 10) :
    b = 0 := by omega

/-- All resulting values/carries refer to the supplied SAME rows and exact widths. -/
theorem physical_eight_one_fifth_eighteen
    (f e c r : Nat → Nat) (M C : Nat)
    (hM : 6 ≤ M) (hMC : M + 1 = C)
    (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hFlatF : carry f M = 0) (hGrowE : carry e M = 1)
    (hFlatC : carry c C = 0)
    (hF5 : f 5 = 8) (hFL5 : carry f 5 = 1)
    (hFB6 : carry f (M - 6) = 1)
    (hE4 : e 4 = 0) (hEL5 : carry e 5 = 0)
    (hCL5 : carry c 5 = 0) (hRL5 : carry r 5 = 0)
    (hCB5 : carry c (C - 5) = 0)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i) :
    e 5 = 18 ∧ carry e (M - 5) = 1 ∧
    c 5 = 9 ∧ carry c (C - 6) = 0 ∧ r 5 = 18 ∧
    carry f 6 = 0 ∧ carry e 6 = 1 ∧ carry c 6 = 0 ∧ carry r 6 = 1 := by
  have hC : 6 ≤ C := by omega
  have hM4 := active_sixth M 4 hM (by decide)
  have hM5 := active_sixth M 5 hM (by decide)
  have hC5 := active_sixth C 5 hC (by decide)
  have hE5 : e 5 = 18 := by
    simpa only [hFE 5 hM5, hF5, hFL5, hFB6,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_no_overflow f M 5 hM5 hf.2.2.2.1 hFlatF
  have hEInner := carry_bounded e M he.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hEReverse : carry e (M - 5) = (18 + carry e (M - 6)) / 10 := by
    simpa only [hE5, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition e M 5 hM5 he.2.2.2.1).2
  have hEB5 : carry e (M - 5) = 1 :=
    hEReverse.trans (eighteen_reverse_one _ hEInner)
  have hED5 : extended e M (M - 5) = 1 := by
    simpa only [hE4, hEB5, Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod] using
      folded_delay_update e M 4 hM4 he.2.2.2.1
  have hC5Value : c 5 = 9 := by
    simpa only [hEC 5 hC5, hE5, hEL5, hED5, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow e M 5 hM5 hGrowE
  have hCReverse : 0 = (9 + carry c (C - 6)) / 10 := by
    simpa only [hCB5, hC5Value, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition c C 5 hC5 hc.2.2.2.1).2
  have hCB6 : carry c (C - 6) = 0 := nine_reverse_zero _ hCReverse
  have hR5 : r 5 = 18 := by
    simpa only [hCR 5 hC5, hC5Value, hCL5, hCB6,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_no_overflow c C 5 hC5 hc.2.2.2.1 hFlatC
  have hFL6 : carry f 6 = 0 := by
    change (f 5 + carry f 5) / 10 = 0
    rw [hF5, hFL5]
  have hEL6 : carry e 6 = 1 := by
    change (e 5 + carry e 5) / 10 = 1
    rw [hE5, hEL5]
  have hCL6 : carry c 6 = 0 := by
    change (c 5 + carry c 5) / 10 = 0
    rw [hC5Value, hCL5]
  have hRL6 : carry r 6 = 1 := by
    simpa only [hR5, hRL5, Nat.reduceAdd, Nat.reduceDiv] using
      (folded_carry_transition r C 5 hC5 hr.2.2.2.1).1
  exact ⟨hE5, hEB5, hC5Value, hCB6, hR5, hFL6, hEL6, hCL6, hRL6⟩

#print axioms physical_eight_one_fifth_eighteen
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen

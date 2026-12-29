import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The neutral F5=9 branch is incompatible with the SAME flat F->E and growing E->C
maps when the actual reverse C5 carry is zero. All indices use the supplied widths. -/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonNeutralNineObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem low_one_reverse_zero_positive (f b : Nat)
    (hReverse : 0 = (f + b) / 10) :
    0 < (f + 1) % 10 + (f + b) % 10 := by
  have hSumLt : f + b < 10 := by omega
  have hFUpper : f ≤ 9 := by omega
  by_cases hNine : f = 9
  · have hBackZero : b = 0 := by omega
    simpa only [hNine, hBackZero, Nat.reduceAdd, Nat.reduceMod] using
      (by decide : 0 < 9)
  · have hNextLt : f + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hNextLt, Nat.mod_eq_of_lt hSumLt]
    omega

private theorem neutral_nine_core
    (f6 e6 c5 c6 bE5 bE6 bC6 sF7 sE7 sC7 : Nat)
    (hBE5 : bE5 ≤ 1)
    (hEB5 : bE5 = (9 + bE6) / 10)
    (hEC5 : c5 = 9 + bE5 % 10)
    (hCB5 : 0 = (c5 + bC6) / 10)
    (hEB6 : bE6 = (e6 + sE7) / 10)
    (hCB6 : bC6 = (c6 + sC7) / 10)
    (hEC6 : c6 = e6 % 10 + (9 + bE6) % 10)
    (hFB6 : 0 = (f6 + sF7) / 10)
    (hFE6 : e6 = (f6 + 1) % 10 + (f6 + sF7) % 10) : False := by
  have hBE5Lt : bE5 < 10 := by omega
  rw [Nat.mod_eq_of_lt hBE5Lt] at hEC5
  have hC5Lt : c5 < 10 := by omega
  have hBE5Zero : bE5 = 0 := by omega
  have hC5Nine : c5 = 9 := by omega
  have hBE6Zero : bE6 = 0 := by omega
  have hBC6Zero : bC6 = 0 := by omega
  have hE6Lt : e6 < 10 := by omega
  have hC6Lt : c6 < 10 := by omega
  have hEC6Linear : c6 = e6 + 9 := by
    simpa only [hBE6Zero, Nat.add_zero, Nat.reduceMod,
      Nat.mod_eq_of_lt hE6Lt] using hEC6
  have hE6Zero : e6 = 0 := by omega
  have hPositive : 0 < e6 := by
    rw [hFE6]
    exact low_one_reverse_zero_positive f6 sF7 hFB6
  rw [hE6Zero] at hPositive
  exact Nat.lt_irrefl 0 hPositive

/-- Exact two-column carry equations exclude the neutral nine branch. -/
theorem neutral_nine_sixth_scalars
    (f6 e6 c5 c6 bE5 bE6 bC6 sF7 sE7 sC7 : Nat)
    (hBE5 : bE5 ≤ 1)
    (hEB5 : bE5 = (9 + bE6) / 10)
    (hEC5 : c5 = 9 + bE5 % 10)
    (hCB5 : 0 = (c5 + bC6) / 10)
    (hEB6 : bE6 = (e6 + sE7) / 10)
    (hCB6 : bC6 = (c6 + sC7) / 10)
    (hEC6 : c6 = e6 % 10 + (9 + bE6) % 10)
    (hFB6 : 0 = (f6 + sF7) / 10)
    (hFE6 : e6 = (f6 + 1) % 10 + (f6 + sF7) % 10) : False := by
  exact neutral_nine_core f6 e6 c5 c6 bE5 bE6 bC6 sF7 sE7 sC7
    hBE5 hEB5 hEC5 hCB5 hEB6 hCB6 hEC6 hFB6 hFE6

private theorem active_seventh (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 6) :
    i < L := by omega

/-- SAME F/E/C rows, complete maps and actual reflected carries. -/
theorem physical_neutral_nine_impossible
    (f e c : Nat → Nat) (M C : Nat)
    (hM : 7 ≤ M) (hMC : M + 1 = C)
    (hf : Admissible M f) (he : Admissible M e) (hc : Admissible C c)
    (hFlatF : carry f M = 0) (hGrowE : carry e M = 1)
    (hF5 : f 5 = 9) (hFL5 : carry f 5 = 1)
    (hFB6 : carry f (M - 6) = 0)
    (hE4 : e 4 = 0) (hEL5 : carry e 5 = 0)
    (hCB5 : carry c (C - 5) = 0)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i) : False := by
  have hC : 7 ≤ C := by omega
  have hM4 := active_seventh M 4 hM (by decide)
  have hM5 := active_seventh M 5 hM (by decide)
  have hM6 := active_seventh M 6 hM (by decide)
  have hC5 := active_seventh C 5 hC (by decide)
  have hC6 := active_seventh C 6 hC (by decide)
  have hE5 : e 5 = 9 := by
    simpa only [hFE 5 hM5, hF5, hFL5, hFB6,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_no_overflow f M 5 hM5 hf.2.2.2.1 hFlatF
  have hFL6 : carry f 6 = 1 := by
    change (f 5 + carry f 5) / 10 = 1
    rw [hF5, hFL5]
  have hEL6 : carry e 6 = 0 := by
    change (e 5 + carry e 5) / 10 = 0
    rw [hE5, hEL5]
  have hBE5 := carry_bounded e M he.2.2.1 (M - 5) (Nat.sub_le M 5)
  have hEB5 : carry e (M - 5) = (9 + carry e (M - 6)) / 10 := by
    simpa only [hE5, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition e M 5 hM5 he.2.2.2.1).2
  have hED5 : extended e M (M - 5) = carry e (M - 5) % 10 := by
    simpa only [hE4, Nat.zero_add, Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update e M 4 hM4 he.2.2.2.1
  have hEC5 : c 5 = 9 + carry e (M - 5) % 10 := by
    simpa only [hEC 5 hC5, hE5, hEL5, hED5,
      Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow e M 5 hM5 hGrowE
  have hCB5Eq : 0 = (c 5 + carry c (C - 6)) / 10 := by
    simpa only [hCB5, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition c C 5 hC5 hc.2.2.2.1).2
  have hEB6 : carry e (M - 6) = (e 6 + carry e (M - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition e M 6 hM6 he.2.2.2.1).2
  have hCB6 : carry c (C - 6) = (c 6 + carry c (C - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition c C 6 hC6 hc.2.2.2.1).2
  have hED6 : extended e M (M - 6) = (9 + carry e (M - 6)) % 10 := by
    simpa only [hE5, Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update e M 5 hM5 he.2.2.2.1
  have hEC6 : c 6 = e 6 % 10 + (9 + carry e (M - 6)) % 10 := by
    simpa only [hEC 6 hC6, hEL6, hED6, Nat.add_zero] using
      folded_emission_overflow e M 6 hM6 hGrowE
  have hFB6Eq : 0 = (f 6 + carry f (M - 7)) / 10 := by
    simpa only [hFB6, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition f M 6 hM6 hf.2.2.2.1).2
  have hFE6 : e 6 = (f 6 + 1) % 10 + (f 6 + carry f (M - 7)) % 10 := by
    simpa only [hFE 6 hM6, hFL6, Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow f M 6 hM6 hf.2.2.2.1 hFlatF
  exact neutral_nine_sixth_scalars
    (f 6) (e 6) (c 5) (c 6) (carry e (M - 5)) (carry e (M - 6))
    (carry c (C - 6)) (carry f (M - 7)) (carry e (M - 7)) (carry c (C - 7))
    hBE5 hEB5 hEC5 hCB5Eq hEB6 hCB6 hEC6 hFB6Eq hFE6

#print axioms neutral_nine_sixth_scalars
#print axioms physical_neutral_nine_impossible
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonNeutralNineObstruction

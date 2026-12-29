import P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
import P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
Apply the complete two-flat classification at the SAME terminal column6.
Both G5=7 and G5=16 retain their original reflected carry correlations. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenDelayedTerminalCases (a e A z : Nat) : Prop :=
  (a = 2 ∧ e = 9 ∧ A = 0) ∨
  (a = 7 ∧ e = 14 ∧ A = 0) ∨
  (a = 8 ∧ e = 15 ∧ A = 0) ∨
  (a = 9 ∧ e = 16 ∧ A = 0) ∨
  (a = 9 ∧ e = 17 ∧ A = 1 ∧ z = 1) ∨
  (a = 11 ∧ e = 9 ∧ A = 1) ∨
  (a = 16 ∧ e = 14 ∧ A = 1) ∨
  (a = 17 ∧ e = 15 ∧ A = 1) ∨
  (a = 18 ∧ e = 16 ∧ A = 1)

def SixteenDelayedTerminalCases (a e A : Nat) : Prop :=
  (a = 2 ∧ e = 9 ∧ A = 0) ∨
  (a = 7 ∧ e = 14 ∧ A = 0) ∨
  (a = 8 ∧ e = 15 ∧ A = 0) ∨
  (a = 11 ∧ e = 9 ∧ A = 1) ∨
  (a = 16 ∧ e = 14 ∧ A = 1) ∨
  (a = 17 ∧ e = 15 ∧ A = 1) ∨
  (a = 18 ∧ e = 16 ∧ A = 1)

def ElevenElevenTerminalSeventhResult (g : Nat → Nat) (N d6 : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  ElevenElevenTerminalSixth g N ∧
  TwoFlatReverseOneLowCases (e 6) (b 6) d6
    (carry e (N - 6)) (carry b (N - 6)) ∧
  (g 5 = 7 → SevenDelayedTerminalCases (g 6) (e 6)
    (carry g (N - 6)) (carry g (N - 7))) ∧
  (g 5 = 16 → SixteenDelayedTerminalCases (g 6) (e 6) (carry g (N - 6)))

private theorem coefficient_cases (e b d x y : Nat)
    (h : TwoFlatReverseOneLowCases e b d x y) :
    e = 9 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 := by
  rcases h with h9 | h14 | h15 | h16 | h17
  · exact Or.inl h9.1
  · exact Or.inr (Or.inl h14.1)
  · exact Or.inr (Or.inr (Or.inl h15.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h16.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h17.1)))

private theorem seven_delayed_cases
    (a e A z : Nat) (ha : a ≤ 18) (hA : A ≤ 1) (hz : z ≤ 1)
    (hBack : A = (a + z) / 10)
    (hEmit : e = a % 10 + (7 + A))
    (hE : e = 9 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17) :
    SevenDelayedTerminalCases a e A z := by
  rcases bit_cases A hA with hZero | hOne
  · subst A
    have hA9 : a ≤ 9 := by omega
    have hLinear : e = a + 7 := by omega
    have hCases : a = 2 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
    rcases hCases with h2 | h7 | h8 | h9
    · exact Or.inl ⟨h2, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨h7, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h8, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, by omega, rfl⟩)))
  · subst A
    have hA9 : 9 ≤ a := by omega
    by_cases hNine : a = 9
    · have hZ : z = 1 := by omega
      have hE17 : e = 17 := by
        simpa only [hNine, Nat.reduceMod, Nat.reduceAdd] using hEmit
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hNine, hE17, rfl, hZ⟩))))
    · have hA10 : 10 ≤ a := by omega
      have hLinear : e + 2 = a := by omega
      have hCases : a = 11 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
      rcases hCases with h11 | h16 | h17 | h18
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h11, by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h16, by omega, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h17, by omega, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h18, by omega, rfl⟩)))))))

private theorem sixteen_delayed_cases
    (a e A z : Nat) (ha : a ≤ 18) (hA : A ≤ 1) (hz : z ≤ 1)
    (hBack : A = (a + z) / 10)
    (hEmit : e = (a + 1) % 10 + (6 + A))
    (hE : e = 9 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17) :
    SixteenDelayedTerminalCases a e A := by
  rcases bit_cases A hA with hZero | hOne
  · subst A
    have hA9 : a ≤ 9 := by omega
    have hNoNine : a ≠ 9 := by
      intro hNine
      have hE6 : e = 6 := by
        simpa only [hNine, Nat.reduceAdd, Nat.reduceMod] using hEmit
      omega
    have hA8 : a ≤ 8 := by omega
    have hLinear : e = a + 7 := by omega
    have hCases : a = 2 ∨ a = 7 ∨ a = 8 := by omega
    rcases hCases with h2 | h7 | h8
    · exact Or.inl ⟨h2, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨h7, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h8, by omega, rfl⟩))
  · subst A
    have hA9 : 9 ≤ a := by omega
    have hNoNine : a ≠ 9 := by
      intro hNine
      have hE7 : e = 7 := by
        simpa only [hNine, Nat.reduceAdd, Nat.reduceMod] using hEmit
      omega
    have hA10 : 10 ≤ a := by omega
    have hLinear : e + 2 = a := by omega
    have hCases : a = 11 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
    rcases hCases with h11 | h16 | h17 | h18
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h16, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, by omega, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h18, by omega, rfl⟩)))))

private theorem next_sub_six (N : Nat) : N + 1 - 6 = N - 5 := by omega
private theorem next_sub_seven (N : Nat) : N + 1 - 7 = N - 6 := by omega
private theorem seven_mod_bit (A : Nat) (hA : A ≤ 1) : (7 + A) % 10 = 7 + A := by omega
private theorem sixteen_mod_bit (A : Nat) (hA : A ≤ 1) : (16 + A) % 10 = 6 + A := by omega

/-- Preserve the whole old terminal sixth result and attach the exact
two-flat output classification at active column6 on the same rows. -/
theorem terminal_eleven_eleven_seventh
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenElevenTerminalSixth g N)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    ElevenElevenTerminalSeventhResult g N
      (nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6) := by
  have hSavedOld := hOld
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have hLowD : rawD 6 ≤ 9 := hD6
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have h5N : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 7) hN
  have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h6Next : 6 < N + 1 := Nat.lt_trans h6N (Nat.lt_succ_self N)
  obtain ⟨hChoices, _hE5, _hB5, hEBack6, hBBack6, hELow6, hBLow6⟩ := hOld
  have hEBack : carry e (N + 1 - 6) = 1 := by
    simpa only [next_sub_six] using hEBack6
  have hBBack : carry b (N + 1 - 6) = 1 := by
    simpa only [next_sub_six] using hBBack6
  have hTwoRaw := physical_two_flat_reverse_one_low e (N + 1) 6
    he h6Next hEFlat hBFlat hELow6 hBLow6 hEBack hBBack hLowD
  have hTwo : TwoFlatReverseOneLowCases (e 6) (b 6) (rawD 6)
      (carry e (N - 6)) (carry b (N - 6)) := by
    simpa only [Nat.reduceAdd, next_sub_seven] using hTwoRaw
  have hEValues := coefficient_cases (e 6) (b 6) (rawD 6)
    (carry e (N - 6)) (carry b (N - 6)) hTwo
  have hABit := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hZBit := carry_bounded g N hg.2.2.1 (N - 7) (Nat.sub_le N 7)
  have hBack6 : carry g (N - 6) = (g 6 + carry g (N - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 6 h6N hg.2.2.2.1).2
  have hDelay5 : extended g N (N - 6) =
      (g 5 + carry g (N - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hEmit6 : e 6 =
      (g 6 + carry g 6) % 10 + (g 5 + carry g (N - 6)) % 10 := by
    simpa only [hDelay5] using folded_emission_overflow g N 6 h6N hcG
  rcases hChoices with ⟨hSeven, _hBack5, hLow6⟩ | ⟨hSixteen, _hBack5, hLow6⟩
  · have hEmitSeven : e 6 = g 6 % 10 + (7 + carry g (N - 6)) := by
      simpa only [hSeven, hLow6, Nat.add_zero, seven_mod_bit _ hABit] using hEmit6
    have hValues := seven_delayed_cases (g 6) (e 6)
      (carry g (N - 6)) (carry g (N - 7)) (hg.2.2.1 6 h6N)
      hABit hZBit hBack6 hEmitSeven hEValues
    exact ⟨hSavedOld, hTwo, (fun _ => hValues),
      (fun hSixteen => ((by decide : (7 : Nat) ≠ 16) (hSeven.symm.trans hSixteen)).elim)⟩
  · have hEmitSixteen : e 6 = (g 6 + 1) % 10 + (6 + carry g (N - 6)) := by
      simpa only [hSixteen, hLow6, sixteen_mod_bit _ hABit] using hEmit6
    have hValues := sixteen_delayed_cases (g 6) (e 6)
      (carry g (N - 6)) (carry g (N - 7)) (hg.2.2.1 6 h6N)
      hABit hZBit hBack6 hEmitSixteen hEValues
    exact ⟨hSavedOld, hTwo,
      (fun hSeven => ((by decide : (16 : Nat) ≠ 7) (hSixteen.symm.trans hSeven)).elim),
      (fun _ => hValues)⟩

#print axioms terminal_eleven_eleven_seventh
end P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal

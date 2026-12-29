import P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement

/-! SOURCE_ONLY_UNCOMPILED.
A consequence of the retained G3=7, G4=10/11 alternatives.
The original low D3 premise is used. No D4 bound is assumed:
G4=10 instead forces D4>=15, while G4=11 keeps both correlated terminal pairs. -/
namespace P196.Direct196Nongrowth.TerminalSevenFifthConsequence
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenFifthTerminalScalars (g e b d3 d4 x y z : Nat) : Prop :=
  (g = 10 → e = 8 ∧ b = 17 + x ∧ z = 1 ∧ d3 = 9 ∧ d4 = 15 + 2 * x + y) ∧
  (g = 11 → e = 9 ∧ x = 0 ∧ b = 9 ∧ z = y ∧
    ((y = 0 ∧ d3 = 8 ∧ d4 = 9) ∨ (y = 1 ∧ d3 = 9 ∧ d4 = 0))) ∧
  (d4 ≤ 9 → g = 11)

def TerminalSevenFifthResult (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  e 3 = 17 ∧ carry e 4 = 1 ∧ carry b 4 = 1 ∧ carry e (N - 3) = 0 ∧
  SevenFifthTerminalScalars (g 4) (e 4) (b 4) (d 3) (d 4)
    (carry e (N - 4)) (carry b (N - 4)) (carry b (N - 3))

private theorem ten_terminal_case
    (e b d3 d4 x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 10 % 10 + 8)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hBack : z = (b + y) / 10)
    (hD3 : d3 = 8 + z)
    (hD4 : d4 = (b + 1) % 10 + (b + y) % 10) :
    e = 8 ∧ b = 17 + x ∧ z = 1 ∧ d3 = 9 ∧ d4 = 15 + 2 * x + y := by
  have hE8 : e = 8 := by simpa only [Nat.reduceMod, Nat.zero_add] using hE
  rw [hE8] at hB
  have hSmall : 8 + x < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hB
  simp only [Nat.reduceAdd, Nat.reduceMod] at hB
  have hBVal : b = 17 + x := by omega
  have hQ : (b + y) / 10 = 1 := by omega
  have hQ1 : (b + 1) / 10 = 1 := by omega
  have hM := Nat.mod_add_div (b + y) 10
  have hM1 := Nat.mod_add_div (b + 1) 10
  rw [hQ] at hM
  rw [hQ1] at hM1
  exact ⟨hE8, hBVal, by omega, by omega, by omega⟩

private theorem eleven_terminal_case
    (e b d3 d4 x y z : Nat) (_hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 11 % 10 + 8) (hEBack : 0 = (e + x) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hBack : z = (b + y) / 10)
    (hD3 : d3 = 8 + z)
    (hD4 : d4 = (b + 1) % 10 + (b + y) % 10) :
    e = 9 ∧ x = 0 ∧ b = 9 ∧ z = y ∧
    ((y = 0 ∧ d3 = 8 ∧ d4 = 9) ∨ (y = 1 ∧ d3 = 9 ∧ d4 = 0)) := by
  have hE9 : e = 9 := by simpa only [Nat.reduceMod, Nat.reduceAdd] using hE
  have hX : x = 0 := by omega
  rw [hE9, hX] at hB
  simp only [Nat.reduceAdd, Nat.reduceMod] at hB
  have hBY : z = y := by simpa only [hB, nine_bit y hy] using hBack
  refine ⟨hE9, hX, hB, hBY, ?_⟩
  rcases bit_cases y hy with hY0 | hY1
  · left
    rw [hB, hY0] at hD4
    simp only [Nat.reduceAdd, Nat.reduceMod] at hD4
    exact ⟨hY0, by omega, hD4⟩
  · right
    rw [hB, hY1] at hD4
    simp only [Nat.reduceAdd, Nat.reduceMod] at hD4
    exact ⟨hY1, by omega, hD4⟩

/-- An original-arithmetic consequence, with no low-D4 hypothesis. -/
theorem seven_fifth_terminal_scalars
    (g e b d3 d4 x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hG : g = 10 ∨ g = 11) (hE : e = g % 10 + 8)
    (hEBack : 0 = (e + x) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hBack : z = (b + y) / 10) (hD3 : d3 = 8 + z)
    (hD4 : d4 = (b + 1) % 10 + (b + y) % 10) :
    SevenFifthTerminalScalars g e b d3 d4 x y z := by
  have hTen : g = 10 →
      e = 8 ∧ b = 17 + x ∧ z = 1 ∧ d3 = 9 ∧ d4 = 15 + 2 * x + y := by
    intro h10
    exact ten_terminal_case e b d3 d4 x y z hx hy
      (by simpa only [h10] using hE) hB hBack hD3 hD4
  have hEleven : g = 11 →
      e = 9 ∧ x = 0 ∧ b = 9 ∧ z = y ∧
      ((y = 0 ∧ d3 = 8 ∧ d4 = 9) ∨ (y = 1 ∧ d3 = 9 ∧ d4 = 0)) := by
    intro h11
    exact eleven_terminal_case e b d3 d4 x y z hx hy
      (by simpa only [h11] using hE) hEBack hB hBack hD3 hD4
  refine ⟨hTen, hEleven, ?_⟩
  intro hLow4
  rcases hG with h10 | h11
  · have hHigh := (hTen h10).2.2.2.2
    omega
  · exact h11

private theorem ten_eleven_div_bit (a x : Nat) (ha : a = 10 ∨ a = 11)
    (hx : x ≤ 1) : (a + x) / 10 = 1 := by
  rcases ha with h10 | h11 <;> omega

private theorem seventeen_div_bit (x : Nat) (hx : x ≤ 1) :
    (17 + x) / 10 = 1 := by omega

private theorem seventeen_flat_value (x : Nat) (hx : x ≤ 1) :
    (17 + x) % 10 + 17 % 10 = 14 + x := by
  have hQ : (17 + x) / 10 = 1 := seventeen_div_bit x hx
  have hM := Nat.mod_add_div (17 + x) 10
  rw [hQ] at hM
  simp only [Nat.reduceMod]
  omega

private theorem fourteen_two_bits_div (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    (14 + x + y) / 10 = 1 := by omega

theorem physical_terminal_seven_fifth_consequence
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 7)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD3 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 3 ≤ 9)
    (hSmall : g 4 = 10 ∨ g 4 = 11) :
    TerminalFourthMap g N ∧ TerminalSevenFifthResult g N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  change carry e (N + 1) = 0 at hcE
  change carry b (N + 1) = 0 at hcB
  change d 3 ≤ 9 at hD3
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hcE, if_true] using admissible_next e (N + 1) he
  have hN4 : 4 ≤ N := by omega
  have h2 : 2 < N := by omega
  have h3 : 3 < N := by omega
  have h4 : 4 < N := by omega
  have h3Next : 3 < N + 1 := by omega
  have h4Next : 4 < N + 1 := by omega
  have hI3 : N + 1 - 1 - 3 = N - 3 := by omega
  have hI4 : N + 1 - 4 = N - 3 ∧ N + 1 - 1 - 4 = N - 4 := by omega
  have hMap := physical_terminal100_ten_nine_nine_fourth_map
    g N hg hN4 hg0 hg1 hg2 hcG hcE hcB
  have hX4 := carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hE4Bit := carry_bounded e (N + 1) he.2.2.1 (N - 3)
    (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hB4Bit := carry_bounded b (N + 1) hb.2.2.1 (N - 3)
    (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hPair : terminalFourthValues 7 (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3) := by
    simpa only [hg3] using hMap.2
  have hZero := terminal_seven_fourth_zero_port
    (carry g (N - 4)) (carry e (N - 3)) (carry b (N - 3))
    (d 2) (d 3) hX4 hE4Bit hB4Bit hPair hD3
  have hEBack4 : carry e (N - 3) = 0 := hZero.1
  have hGBack4 : carry g (N - 4) = 1 := by
    have hEq : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition g N 4 h4 hg.2.2.2.1).2
    exact hEq.trans (ten_eleven_div_bit (g 4) (carry g (N - 5)) hSmall
      (carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)))
  have hGBack3 : carry g (N - 3) = 0 := by
    have hEq := hMap.1
    simpa only [hg3, hGBack4, Nat.reduceAdd, Nat.reduceDiv] using hEq
  have hLowG1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hg0]
  have hLowG2 : carry g 2 = 1 := by
    change (g 1 + carry g 1) / 10 = 1
    rw [hg1, hLowG1]
  have hLowG3 : carry g 3 = 1 := by
    change (g 2 + carry g 2) / 10 = 1
    rw [hg2, hLowG2]
  have hLowG4 : carry g 4 = 0 := by
    change (g 3 + carry g 3) / 10 = 0
    rw [hg3, hLowG3]
  have hDelay2 : extended g N (N - 3) = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg2, hGBack3,
      Nat.add_zero, Nat.reduceMod] using folded_delay_update g N 2 h2 hg.2.2.2.1
  have hE3 : e 3 = 17 := by
    simpa only [hDelay2, hg3, hLowG3, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 3 h3 hcG
  have hELow3Bit := carry_bounded e (N + 1) he.2.2.1 3 (Nat.le_of_lt h3Next)
  have hBLow3Bit := carry_bounded b (N + 1) hb.2.2.1 3 (Nat.le_of_lt h3Next)
  have hELow4 : carry e 4 = 1 := by
    change (e 3 + carry e 3) / 10 = 1
    rw [hE3]
    exact seventeen_div_bit (carry e 3) hELow3Bit
  have hB3 : b 3 = 14 + carry e 3 := by
    have hEq := folded_emission_no_overflow e (N + 1) 3 h3Next he.2.2.2.1 hcE
    simpa only [hI3, hEBack4, hE3, Nat.add_zero,
      seventeen_flat_value (carry e 3) hELow3Bit] using hEq
  have hBLow4 : carry b 4 = 1 := by
    change (b 3 + carry b 3) / 10 = 1
    rw [hB3]
    exact fourteen_two_bits_div (carry e 3) (carry b 3) hELow3Bit hBLow3Bit
  have hDelay3 : extended g N (N - 4) = 8 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg3, hGBack4, Nat.reduceMod] using
      folded_delay_update g N 3 h3 hg.2.2.2.1
  have hE4 : e 4 = g 4 % 10 + 8 := by
    simpa only [hDelay3, hLowG4, Nat.add_zero] using
      folded_emission_overflow g N 4 h4 hcG
  have hEReverse4 : 0 = (e 4 + carry e (N - 4)) / 10 := by
    simpa only [hI4.1, hI4.2, hEBack4] using
      (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
  have hB4 : b 4 = (e 4 + 1) % 10 + (e 4 + carry e (N - 4)) % 10 := by
    simpa only [hI4.2, hELow4] using
      folded_emission_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hcE
  have hBReverse4 : carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 := by
    simpa only [hI4.1, hI4.2] using
      (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
  have hD4 : d 4 = (b 4 + 1) % 10 + (b 4 + carry b (N - 4)) % 10 := by
    simpa only [hI4.2, hBLow4] using
      folded_emission_no_overflow b (N + 1) 4 h4Next hb.2.2.2.1 hcB
  have hScalars := seven_fifth_terminal_scalars
    (g 4) (e 4) (b 4) (d 3) (d 4)
    (carry e (N - 4)) (carry b (N - 4)) (carry b (N - 3))
    (carry_bounded e (N + 1) he.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
    hSmall hE4 hEReverse4 hB4 hBReverse4 hZero.2.2 hD4
  exact ⟨hMap, hE3, hELow4, hBLow4, hEBack4, hScalars⟩

#print axioms seven_fifth_terminal_scalars
#print axioms physical_terminal_seven_fifth_consequence
end P196.Direct196Nongrowth.TerminalSevenFifthConsequence

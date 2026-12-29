import P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The existing terminalFourthValues map is consumed directly. With G3=11,
the explicit low D3 premise forces terminal Eback4=0 and D3=8+Bback4.
The SAME growing G->E edge then excludes G4=8. No D4 premise is used. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def ElevenTerminalPorts (g d : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  d 2 = 0 ∧ carry e (N - 3) = 0 ∧
  d 3 = 8 + carry b (N - 3) ∧ g 4 ≠ 8

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem eleven_values (x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    terminalFourthValues 11 x y z = (0, 8 + 2 * y + z) := by
  rcases bit_cases x hx with rfl | rfl <;>
    rcases bit_cases y hy with rfl | rfl <;>
    rcases bit_cases z hz with rfl | rfl <;> decide

private theorem eleven_low_core (a b x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hPair : terminalFourthValues 11 x y z = (a, b)) (hLow : b ≤ 9) :
    a = 0 ∧ y = 0 ∧ b = 8 + z := by
  have hClosed : (0, 8 + 2 * y + z) = (a, b) :=
    (eleven_values x y z hx hy hz).symm.trans hPair
  have hA : a = 0 := (congrArg (fun p : Nat × Nat => p.1) hClosed).symm
  have hB : b = 8 + 2 * y + z :=
    (congrArg (fun p : Nat × Nat => p.2) hClosed).symm
  have hY : y = 0 := by omega
  exact ⟨hA, hY, by simpa only [hY, Nat.mul_zero, Nat.add_zero] using hB⟩

private theorem active_fifth (N : Nat) (hN : 5 ≤ N) :
    3 < N ∧ 4 < N ∧ 3 ≤ N := by omega

private theorem fourth_sub (N : Nat) : N - 1 - 3 = N - 4 := by omega
private theorem fifth_sub (N : Nat) : N - 1 - 4 = N - 5 := by omega
private theorem next_fifth_sub (N : Nat) : N + 1 - 4 = N - 3 := by omega

private theorem small_divisions (c : Nat) (hc : c ≤ 1) :
    (11 + c) / 10 = 1 ∧ (8 + c) / 10 = 0 := by omega

private theorem ten_cannot_have_zero_carry (c : Nat)
    (h : 0 = (10 + c) / 10) : False := by omega

/-- The SAME growing edge with source third11 cannot have source fifth8
when the fourth reflected carry of its output is zero. -/
theorem growing_eleven_fifth_ne_eight
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hcG : carry g N = 1) (hG3 : g 3 = 11)
    (hZero : carry (nextColumns g N) (N - 3) = 0) : g 4 ≠ 8 := by
  intro hG4
  let e := nextColumns g N
  have hEZero : carry e (N - 3) = 0 := hZero
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  obtain ⟨h3N, h4N, h3Le⟩ := active_fifth N hN
  have hLow3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact (small_divisions (carry g 3) hLow3Bound).1
  have hBack5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hBack4Eq : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
    simpa only [fifth_sub] using
      (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
  have hBack4 : carry g (N - 4) = 0 := by
    rw [hG4] at hBack4Eq
    exact hBack4Eq.trans (small_divisions (carry g (N - 5)) hBack5Bound).2
  have hDelay : extended g N (N - 4) = 1 := by
    simpa only [Nat.reduceAdd, fourth_sub, hG3, hBack4, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hEmission := folded_emission_overflow g N 4 h4N hcG
  have hE4 : e 4 = 10 := by
    simpa only [hG4, hLow4, hDelay, Nat.reduceAdd, Nat.reduceMod] using hEmission
  have h4Next : 4 < N + 1 := Nat.lt_of_lt_of_le h4N (Nat.le_succ N)
  have hEBack : carry e (N - 3) =
      (e 4 + carry e (N - 4)) / 10 := by
    simpa only [next_fifth_sub, Nat.add_sub_cancel] using
      (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
  have hImpossible : 0 = (10 + carry e (N - 4)) / 10 := by
    simpa only [hEZero, hE4] using hEBack
  exact ten_cannot_have_zero_carry (carry e (N - 4)) hImpossible

/-- Consume an existing full terminal coordinate map, retain it literally,
and attach the G3=11 low-D3 consequences to the SAME supplied rows. -/
theorem physical_terminal_eleven_low_fifth
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hG3 : g 3 = 11)
    (hMap : terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3))
    (hD3 : d 3 ≤ 9) :
    (terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3)) ∧
    ElevenTerminalPorts g d N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have hX := carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hY := carry_bounded e (N + 1) he.2.2.1 (N - 3)
    (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hZ := carry_bounded b (N + 1) hb.2.2.1 (N - 3)
    (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hPair : terminalFourthValues 11 (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3) := by
    simpa only [hG3] using hMap
  have hSelected := eleven_low_core (d 2) (d 3) (carry g (N - 4))
    (carry e (N - 3)) (carry b (N - 3)) hX hY hZ hPair hD3
  have hNe := growing_eleven_fifth_ne_eight g N hg hN hcG hG3 hSelected.2.1
  refine ⟨hMap, ?_⟩
  change d 2 = 0 ∧ carry e (N - 3) = 0 ∧
    d 3 = 8 + carry b (N - 3) ∧ g 4 ≠ 8
  exact ⟨hSelected.1, hSelected.2.1, hSelected.2.2, hNe⟩

#print axioms growing_eleven_fifth_ne_eight
#print axioms physical_terminal_eleven_low_fifth
end P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

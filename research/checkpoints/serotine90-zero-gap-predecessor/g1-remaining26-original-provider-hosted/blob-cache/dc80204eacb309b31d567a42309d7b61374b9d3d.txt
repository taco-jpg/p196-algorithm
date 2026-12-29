import Lean
import P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Refine the SAME growing B -> S edge when S3=11 and12<=S4<=18.
The accepted private eleven_after_two/eleven_after_eleven suppliers are reused
by their exact original names. The accepted generic growing inverse handles
the interior fifth differences; only the endpoint18 needs new arithmetic.
The complete earlier growing574 contract is retained. -/
namespace P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedElevenAncestor[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def EighteenBoundary (a p x y : Nat) : Prop :=
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)

def TenElevenGrowingPorts (b : Nat → Nat) (H : Nat) : Prop :=
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    EighteenBoundary (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem strict_bit (x : Nat) (hx : x ≤ 1) : x < 2 := by omega

private theorem active_five (H i : Nat) (hH : 6 ≤ H) (hi : i ≤ 5) :
    i < H := by omega

private theorem third_binary (a low back : Nat)
    (h : (a = 2 ∧ low = 0 ∧ back = 0) ∨
      (a = 11 ∧ low = 1 ∧ back = 1)) :
    a = 2 + 9 * low ∧ low ≤ 1 := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩

private theorem third_profile
    (a low x y : Nat) (ha : a ≤ 18) (hlow : low ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : x = (a + y) / 10)
    (hEmit : 11 = (a + low) % 10 + (2 + 9 * low + x) % 10) :
    a = 9 + 9 * x ∧ (a + low) / 10 = x ∧
    low ≤ x ∧ (x = 0 → y = 0) := by
  rcases bit_cases low hlow with hZero | hOne
  · subst low
    have hSource := savedElevenAncestor[eleven_after_two]
      a x y ha hx hy hBack
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hEmit)
    rcases hSource with ⟨hA, hY⟩ | hA
    · subst a
      subst y
      have hX : x = 0 := by
        simpa only [Nat.reduceAdd, Nat.reduceDiv] using hBack
      subst x
      exact ⟨rfl, rfl, by decide, fun _ => rfl⟩
    · subst a
      have hX : x = 1 := by omega
      rw [hX]
      exact ⟨rfl, rfl, by decide, by omega⟩
  · subst low
    have hA := savedElevenAncestor[eleven_after_eleven]
      a x y ha hx hy hBack
      (by simpa only [Nat.mul_one, Nat.reduceAdd] using hEmit)
    subst a
    have hX : x = 1 := by omega
    rw [hX]
    exact ⟨rfl, rfl, by decide, by omega⟩

private theorem eighteen_sources
    (a p x y : Nat) (_ha : a ≤ 18) (hp : p ≤ 1)
    (hx : x ≤ 1) (_hy : y ≤ 1)
    (hPrev : p = (9 + 9 * p + x) / 10)
    (hBack : x = (a + y) / 10)
    (hEmit : 18 = (a + p) % 10 + (9 + 9 * p + x) % 10) :
    a = 9 + 9 * x ∧ (a + p) / 10 = x ∧ EighteenBoundary a p x y := by
  have hResidue := Nat.mod_lt (a + p) (by decide : 0 < 10)
  have hDivision := Nat.mod_add_div (a + p) 10
  rcases bit_cases p hp with hP | hP
  · subst p
    rcases bit_cases x hx with hX | hX
    · subst x
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMod] at hEmit
      have hA : a = 9 := by omega
      have hY : y = 0 := by omega
      exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, hA, hY⟩⟩
    · subst x
      omega
  · subst p
    rcases bit_cases x hx with hX | hX
    · subst x
      simp only [Nat.mul_one, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hEmit
      omega
    · subst x
      simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hEmit
      have hA : a = 18 := by omega
      exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, hA⟩⟩

private theorem high_fifth_sources
    (s a p x y : Nat) (hs : 12 ≤ s ∧ s ≤ 18)
    (ha : a ≤ 18) (hp : p ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hPrev : p = (9 + 9 * p + x) / 10)
    (hBack : x = (a + y) / 10)
    (hEmit : s = (a + p) % 10 + (9 + 9 * p + x) % 10) :
    a = (s - 9) + 9 * x ∧ (a + p) / 10 = x ∧
    (s = 18 → EighteenBoundary a p x y) := by
  by_cases hE : s = 18
  · have hEmit18 : 18 = (a + p) % 10 + (9 + 9 * p + x) % 10 :=
      hE.symm.trans hEmit
    have h := eighteen_sources a p x y ha hp hx hy hPrev hBack hEmit18
    refine ⟨?_, h.2.1, fun _ => h.2.2⟩
    simpa only [hE, Nat.reduceSub] using h.1
  · have hB : 1 ≤ s - 9 := by omega
    have hB8 : s - 9 ≤ 8 := by omega
    have hSum : 9 + (s - 9) = s := by omega
    have hPrevious : SevenColumn.carry (9 + 9 * p) x = p := hPrev.symm
    have hReverse : SevenColumn.carry a y = x := hBack.symm
    have hValue : 9 + (s - 9) =
        SevenColumn.lowDigit a p + SevenColumn.lowDigit (9 + 9 * p) x := by
      simpa only [hSum, SevenColumn.lowDigit] using hEmit
    have h := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      9 (s - 9) p a x y hB hB8 (by omega) (by omega) (by omega) (by omega)
      hPrevious hValue hReverse
    exact ⟨h.1, h.2, fun h => False.elim (hE h)⟩

private theorem sixth_bounds (s t : Nat) (hs : 12 ≤ s)
    (h : s - 9 ≤ t + 1 ∧ t ≤ (s - 9) + 10) :
    s ≤ t + 10 ∧ t ≤ s + 1 := by omega

theorem growing_ten_eleven_ancestor_fifth
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : 12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) :
    FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H := by
  have hSaved := hPrior
  have h2 := active_five H 2 hH (by decide)
  have h3 := active_five H 3 hH (by decide)
  have h4 := active_five H 4 hH (by decide)
  have h5 := active_five H 5 hH (Nat.le_refl 5)
  have hBinary := third_binary (b 2) (carry b 3) (carry b (H - 2))
    hPrior.2.2.2.2.2.1
  have hx := carry_bounded b H hb.2.2.1 (H - 3) (Nat.sub_le H 3)
  have hy := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hz := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBack3 : carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 3 h3 hb.2.2.2.1).2
  have hBack4 : carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 4 h4 hb.2.2.2.1).2
  have hDelay3 : extended b H (H - 3) = (b 2 + carry b (H - 3)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 2 h2 hb.2.2.2.1
  have hEmit3 : 11 = (b 3 + carry b 3) % 10 +
      (2 + 9 * carry b 3 + carry b (H - 3)) % 10 := by
    simpa only [hDelay3, hBinary.1] using
      hS3.symm.trans (folded_emission_overflow b H 3 h3 hPrior.1)
  have hThird := third_profile (b 3) (carry b 3)
    (carry b (H - 3)) (carry b (H - 4))
    (hb.2.2.1 3 h3) hBinary.2 hx hy hBack3 hEmit3
  have hLow4 : carry b 4 = carry b (H - 3) := hThird.2.1
  have hPrevious : carry b (H - 3) =
      (9 + 9 * carry b (H - 3) + carry b (H - 4)) / 10 := by
    simpa only [hThird.1] using hBack3
  have hDelay4 : extended b H (H - 4) = (b 3 + carry b (H - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 3 h3 hb.2.2.2.1
  have hEmit4 : nextColumns b H 4 =
      (b 4 + carry b (H - 3)) % 10 +
      (9 + 9 * carry b (H - 3) + carry b (H - 4)) % 10 := by
    simpa only [hDelay4, hLow4, hThird.1] using
      folded_emission_overflow b H 4 h4 hPrior.1
  have hFifth := high_fifth_sources (nextColumns b H 4) (b 4)
    (carry b (H - 3)) (carry b (H - 4)) (carry b (H - 5))
    hS4 (hb.2.2.1 4 h4) hx hy hz hPrevious hBack4 hEmit4
  have hLow5 : carry b 5 = carry b (H - 4) := by
    change (b 4 + carry b 4) / 10 = carry b (H - 4)
    rw [hLow4]
    exact hFifth.2.1
  have hDelay5 : extended b H (H - 5) = (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4 hb.2.2.2.1
  have hPrevious5 : SevenColumn.carry
      ((nextColumns b H 4 - 9) + 9 * carry b (H - 4))
      (carry b (H - 5)) = carry b (H - 4) := by
    simpa only [SevenColumn.carry, hFifth.1] using hBack4.symm
  have hValue5 : nextColumns b H 5 =
      SevenColumn.lowDigit (b 5) (carry b (H - 4)) +
      SevenColumn.lowDigit
        ((nextColumns b H 4 - 9) + 9 * carry b (H - 4))
        (carry b (H - 5)) := by
    simpa only [SevenColumn.lowDigit, hDelay5, hLow5, hFifth.1] using
      folded_emission_overflow b H 5 h5 hPrior.1
  have hBounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    (nextColumns b H 4 - 9) (carry b (H - 4)) (nextColumns b H 5)
    (b 5) (carry b (H - 5))
    (strict_bit (carry b (H - 4)) hy) (strict_bit (carry b (H - 5)) hz)
    hPrevious5 hValue5
  have hSixth := sixth_bounds (nextColumns b H 4) (nextColumns b H 5) hS4.1 hBounds
  exact ⟨hSaved, hS3, hS4, hThird.1, hLow4, hThird.2.2.1, hThird.2.2.2,
    hFifth.1, hLow5, hBack3, hBack4, hFifth.2.2, hSixth.1, hSixth.2⟩

#print axioms growing_ten_eleven_ancestor_fifth
end P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

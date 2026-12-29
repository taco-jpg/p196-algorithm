import P196.Direct196Nongrowth.Earlier000S12IncomingFourth
import P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts

/-! SOURCE_ONLY_UNCOMPILED at first complete freeze.
The SAME older growing E row contributes at least2+3a to C3.
This removes the two smaller C3 branches in the existing S12 profile.
The original case split is retained; no independent history is reconstructed. -/
namespace P196.Direct196Nongrowth.Earlier000S12DelayedLower
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12IncomingFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem active_four (L i : Nat) (hL : 4 ≤ L) (hi : i ≤ 3) :
    i < L := by omega
private theorem back_three (K : Nat) : K - 1 - 2 = K - 3 := by omega
private theorem delayed_emission_lower
    (a eps z digit low out : Nat) (hBit : eps ≤ 1)
    (hBalance : digit + 10 * eps = 3 + 3 * a + 9 * eps + z)
    (hEmission : out = low + digit) : 2 + 3 * a ≤ out := by omega

theorem s12_older_growing_fourth_lower
    (e : Nat → Nat) (K a : Nat)
    (he : Admissible K e) (hK : 4 ≤ K)
    (hGrow : carry e K = 1)
    (hThird : e 2 = 3 + 3 * a + 9 * carry e (K - 2)) :
    2 + 3 * a ≤ nextColumns e K 3 := by
  have hi2 : 2 < K := active_four K 2 hK (by decide)
  have hi3 : 3 < K := active_four K 3 hK (Nat.le_refl 3)
  have hReverse : carry e (K - 2) = (e 2 + carry e (K - 3)) / 10 := by
    simpa only [back_three] using (folded_carry_transition e K 2 hi2 he.2.2.2.1).2
  have hDelay : extended e K (K - 3) =
      (e 2 + carry e (K - 3)) % 10 := by
    simpa only [back_three, Nat.reduceAdd] using folded_delay_update e K 2 hi2 he.2.2.2.1
  have hRecombine : (e 2 + carry e (K - 3)) % 10 +
      10 * carry e (K - 2) = e 2 + carry e (K - 3) := by
    rw [hReverse]
    exact Nat.mod_add_div (e 2 + carry e (K - 3)) 10
  have hBalance : (e 2 + carry e (K - 3)) % 10 +
      10 * carry e (K - 2) =
      3 + 3 * a + 9 * carry e (K - 2) + carry e (K - 3) :=
    hRecombine.trans (congrArg (fun n : Nat => n + carry e (K - 3)) hThird)
  have hEmission : nextColumns e K 3 =
      (e 3 + carry e 3) % 10 + (e 2 + carry e (K - 3)) % 10 := by
    simpa only [hDelay] using folded_emission_overflow e K 3 hi3 hGrow
  exact delayed_emission_lower a (carry e (K - 2)) (carry e (K - 3))
    ((e 2 + carry e (K - 3)) % 10) ((e 3 + carry e 3) % 10)
    (nextColumns e K 3)
    (carry_bounded e K he.2.2.1 (K - 2) (Nat.sub_le K 2))
    hBalance hEmission

private theorem exclude_small (a c : Nat)
    (hLower : 2 + 3 * a ≤ c)
    (hSmall : c = 1 ∨ (a = 1 ∧ c = 4)) : False := by omega

theorem s12_select_nines_from_lower
    (r c : Nat → Nat) (L a : Nat)
    (hCases : TwoOlderFourthCases r c L a)
    (hLower : 2 + 3 * a ≤ c 3) :
    a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 := by
  rcases hCases with ⟨_, _, _, hC1, _, _⟩ |
    ⟨hA, hR9, hRL4, hRB4, hC, hCB4⟩
  · exact False.elim (exclude_small a (c 3) hLower (Or.inl hC1))
  · rcases hC with ⟨hC4, _⟩ | ⟨hC9, hCL4⟩
    · exact False.elim (exclude_small a (c 3) hLower (Or.inr ⟨hA, hC4⟩))
    · exact ⟨hA, hR9, hRL4, hRB4, hC9, hCL4, hCB4⟩

#print axioms s12_older_growing_fourth_lower
#print axioms s12_select_nines_from_lower
end P196.Direct196Nongrowth.Earlier000S12DelayedLower

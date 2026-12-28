import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
New local consequences of the SAME physical E -> Q -> D nongrowing maps.
The first theorem preserves both free outgoing reflected carries in the
fifteen and sixteen cases. The second consumes its displayed current guard.
The growing theorem records only the SAME G -> E next-position equation.
No admissible-array existence, original196 exclusion or native claim is made.
-/
namespace P196.Direct196Nongrowth.HighFourteenSixteenFuturePorts
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem narrow_high_ports (x q d a b en qn : Nat)
    (_hRange : 14 <= x ∧ x <= 16)
    (_hA : a <= 1) (_hB : b <= 1)
    (_hELow : en = x / 10) (_hQLow : qn = q / 10)
    (_hQBack : (q + b) / 10 = 1)
    (_hEMap : q + 10 * (en + 1) = 2 * x + a)
    (_hQMap : d + 10 * (qn + 1) = 2 * q + b) :
    en = 1 ∧
    ((x = 14 ∧ q = 9 ∧ d = 9 ∧ qn = 0 ∧ a = 1 ∧ b = 1) ∨
     (x = 15 ∧ q = 10 + a ∧ d = 2 * a + b ∧ qn = 1) ∨
     (x = 16 ∧ q = 12 + a ∧ d = 4 + 2 * a + b ∧ qn = 1)) := by
  have hEN : en = 1 := by omega
  have hCases : x = 14 ∨ x = 15 ∨ x = 16 := by omega
  refine ⟨hEN, ?_⟩
  rcases hCases with hFourteen | hFifteen | hSixteen
  · exact Or.inl ⟨hFourteen, by omega, by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨hFifteen, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨hSixteen, by omega, by omega, by omega⟩)

private theorem narrow_lower_one_bound (x q a b en : Nat)
    (_hX : x <= 18) (_hA : a <= 1) (_hB : b <= 1)
    (_hEBack : (x + a) / 10 = 1)
    (_hQBack : (q + b) / 10 = 1)
    (_hELow : en = (x + 1) / 10)
    (_hMap : q + 10 * (en + 1) = 2 * x + 1 + a) :
    14 <= x ∧ en = 1 := by
  have hXNine : 9 <= x := by omega
  have hEN : en = 1 := by omega
  have hQNine : 9 <= q := by omega
  exact ⟨by omega, hEN⟩

private theorem guard_high_upper (x a b : Nat)
    (_hRange : 14 <= x ∧ x <= 18)
    (_hGuard : DoubleLowGuard x (1 + a) b) : x <= 16 := by
  have hNotSeventeen : x ≠ 17 := by
    intro hx
    have hG := _hGuard
    rw [hx] at hG
    unfold DoubleLowGuard at hG
    omega
  have hNotEighteen : x ≠ 18 := by
    intro hx
    have hG := double_guard_excludes_three x (1 + a) b _hGuard
    rw [hx] at hG
    exact hG (by decide)
  omega

theorem nongrowing_high_zero_zero_one_one_ports
    (e : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hi : i < L)
    (hcE : carry e L = 0)
    (hcQ : carry (nextColumns e L) L = 0)
    (hLow : carry e i = 0 ∧ carry (nextColumns e L) i = 0)
    (hBack : carry e (L - i) = 1 ∧
      carry (nextColumns e L) (L - i) = 1)
    (hRange : 14 <= e i ∧ e i <= 16) :
    let q := nextColumns e L
    let d := nextColumns q L
    carry e (i + 1) = 1 ∧
    ((e i = 14 ∧ q i = 9 ∧ d i = 9 ∧ carry q (i + 1) = 0 ∧
      carry e (L - (i + 1)) = 1 ∧ carry q (L - (i + 1)) = 1) ∨
     (e i = 15 ∧ q i = 10 + carry e (L - (i + 1)) ∧
      d i = 2 * carry e (L - (i + 1)) + carry q (L - (i + 1)) ∧
      carry q (i + 1) = 1) ∨
     (e i = 16 ∧ q i = 12 + carry e (L - (i + 1)) ∧
      d i = 4 + 2 * carry e (L - (i + 1)) + carry q (L - (i + 1)) ∧
      carry q (i + 1) = 1)) := by
  let q := nextColumns e L
  let d := nextColumns q L
  have hq : Admissible L q := by
    simpa only [q, nextWidth, hcE, if_true] using
      NormalizationBridge.admissible_next e L he
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  have hA := carry_bounded e L he.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hB := carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hELow : carry e (i + 1) = e i / 10 := by
    change (e i + carry e i) / 10 = e i / 10
    rw [hLow.1, Nat.add_zero]
  have hQLow : carry q (i + 1) = q i / 10 := by
    change (q i + carry q i) / 10 = q i / 10
    rw [hLow.2, Nat.add_zero]
  have hQB := (folded_carry_transition q L i hi hq.2.2.2.1).2
  rw [hIndex, hBack.2] at hQB
  have hEMap := next_column_no_overflow e L i hi he.2.2.2.1 hcE
  change q i + 10 * (carry e (i + 1) + carry e (L - i)) =
    2 * e i + carry e i + carry e (L - 1 - i) at hEMap
  rw [hIndex, hLow.1, hBack.1, Nat.add_zero] at hEMap
  have hQMap := next_column_no_overflow q L i hi hq.2.2.2.1 hcQ
  change d i + 10 * (carry q (i + 1) + carry q (L - i)) =
    2 * q i + carry q i + carry q (L - 1 - i) at hQMap
  rw [hIndex, hLow.2, hBack.2, Nat.add_zero] at hQMap
  exact narrow_high_ports (e i) (q i) (d i)
    (carry e (L - (i + 1))) (carry q (L - (i + 1)))
    (carry e (i + 1)) (carry q (i + 1))
    hRange hA hB hELow hQLow hQB.symm hEMap hQMap

theorem nongrowing_lower_one_zero_guarded_range
    (e : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hi : i < L)
    (hcE : carry e L = 0)
    (hLow : carry e i = 1 ∧ carry (nextColumns e L) i = 0)
    (hBack : carry e (L - i) = 1 ∧
      carry (nextColumns e L) (L - i) = 1)
    (hGuard : DoubleLowGuard (e i)
      (carry e i + carry e (L - (i + 1)))
      (carry (nextColumns e L) i + carry (nextColumns e L) (L - (i + 1)))) :
    14 <= e i ∧ e i <= 16 ∧ carry e (i + 1) = 1 ∧
    nextColumns e L i + 20 =
      2 * e i + 1 + carry e (L - (i + 1)) := by
  let q := nextColumns e L
  have hq : Admissible L q := by
    simpa only [q, nextWidth, hcE, if_true] using
      NormalizationBridge.admissible_next e L he
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  have hA := carry_bounded e L he.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hB := carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hEB := (folded_carry_transition e L i hi he.2.2.2.1).2
  rw [hIndex, hBack.1] at hEB
  have hQB := (folded_carry_transition q L i hi hq.2.2.2.1).2
  rw [hIndex, hBack.2] at hQB
  have hELow : carry e (i + 1) = (e i + 1) / 10 := by
    change (e i + carry e i) / 10 = (e i + 1) / 10
    rw [hLow.1]
  have hMap := next_column_no_overflow e L i hi he.2.2.2.1 hcE
  change q i + 10 * (carry e (i + 1) + carry e (L - i)) =
    2 * e i + carry e i + carry e (L - 1 - i) at hMap
  rw [hIndex, hLow.1, hBack.1] at hMap
  have hLower := narrow_lower_one_bound (e i) (q i)
    (carry e (L - (i + 1))) (carry q (L - (i + 1))) (carry e (i + 1))
    (he.2.2.1 i hi) hA hB hEB.symm hQB.symm hELow hMap
  change DoubleLowGuard (e i)
    (carry e i + carry e (L - (i + 1)))
    (carry q i + carry q (L - (i + 1))) at hGuard
  rw [hLow.1, hLow.2, Nat.zero_add] at hGuard
  have hUpper := guard_high_upper (e i)
    (carry e (L - (i + 1))) (carry q (L - (i + 1)))
    ⟨hLower.1, he.2.2.1 i hi⟩ hGuard
  have hBalance : q i + 20 =
      2 * e i + 1 + carry e (L - (i + 1)) := by
    simpa only [hLower.2] using hMap
  exact ⟨hLower.1, hUpper, hLower.2, hBalance⟩

theorem growing_eleven_two_seven_next_relation
    (g : Nat → Nat) (W : Nat)
    (hg : Admissible W g) (hRoom : 4 <= W)
    (hGrow : carry g W = 1)
    (hPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7)
    (hHigh : 16 <= g 3) :
    4 < W ∧ carry g 4 = 1 ∧ carry g (W - 3) = 1 ∧
    nextColumns g W 4 + 9 + 10 * carry g 5 =
      g 4 + g 3 + carry g (W - 4) := by
  have hWNeFour : W ≠ 4 := by
    intro hW
    have hs := hg.2.2.2.1 0 (by omega : 0 < W)
    rw [hW] at hs
    have hs' : g 0 = g 3 := by simpa using hs
    have hG0 := hPrefix.1
    omega
  have hRoom4 : 4 < W := by omega
  have hLow1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hPrefix.1]
  have hLow2 : carry g 2 = 0 := by
    change (g 1 + carry g 1) / 10 = 0
    rw [hPrefix.2.1, hLow1]
  have hLow3 : carry g 3 = 0 := by
    change (g 2 + carry g 2) / 10 = 0
    rw [hPrefix.2.2, hLow2]
  have hBound3 := hg.2.2.1 3 (by omega : 3 < W)
  have hLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hLow3, Nat.add_zero]
    omega
  have hInner4 := carry_bounded g W hg.2.2.1 (W - 4) (Nat.sub_le _ _)
  have hIndex3 : W - 1 - 3 = W - 4 := by omega
  have hBackEq3 := (folded_carry_transition g W 3 (by omega) hg.2.2.2.1).2
  rw [hIndex3] at hBackEq3
  have hBack3 : carry g (W - 3) = 1 := by omega
  have hMap4 := next_column_overflow_interior g W 4 (by decide)
    hRoom4 hg.2.2.2.1 hGrow
  have hBefore4 : W - 4 + 1 = W - 3 := by omega
  rw [hBefore4, hLow4, hBack3] at hMap4
  refine ⟨hRoom4, hLow4, hBack3, ?_⟩
  omega

#print axioms nongrowing_high_zero_zero_one_one_ports
#print axioms nongrowing_lower_one_zero_guarded_range
#print axioms growing_eleven_two_seven_next_relation
end P196.Direct196Nongrowth.HighFourteenSixteenFuturePorts

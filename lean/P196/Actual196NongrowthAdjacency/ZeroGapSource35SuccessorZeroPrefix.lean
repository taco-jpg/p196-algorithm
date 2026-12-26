import P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput

/-!
SOURCE_ONLY_NATIVE_PENDING.
The SAME preceding nine corridor gives an exact zero prefix in its
growing successor. A positive small column after that zero prefix
then has a complete physical nongrowing successor profile.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nine_prefix_ports_from_right
    (r : Nat → Nat) (W i : Nat)
    (hr : Admissible W r) (hi3 : 3 ≤ i) (hiW : i < W)
    (hNines : ∀ s, 3 ≤ s → s < i → r s = 9)
    (hLow : carry r i = 1) (hHigh : carry r (W-i) = 1) :
    ∀ s, 3 ≤ s → s ≤ i →
      carry r s = 1 ∧ carry r (W-s) = 1 := by
  have hRun : ∀ n, n ≤ i-3 →
      carry r (i-n) = 1 ∧ carry r (W-(i-n)) = 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using And.intro hLow hHigh
    | succ n ih =>
      intro hn
      obtain ⟨hLowNext, hHighNext⟩ := ih (by omega)
      have hj3 : 3 ≤ i-(n+1) := by omega
      have hjI : i-(n+1) < i := by omega
      have hjW : i-(n+1) < W := by omega
      have hIndex : i-(n+1)+1 = i-n := by omega
      have hReflect : W-1-(i-(n+1)) = W-(i-(n+1)+1) := by omega
      have hNine := hNines (i-(n+1)) hj3 hjI
      have hBound := carry_bounded r W hr.2.2.1 (i-(n+1)) (by omega)
      have hLowCell :=
        (folded_carry_transition r W (i-(n+1)) hjW hr.2.2.2.1).1
      rw [hNine, hIndex, hLowNext] at hLowCell
      have hLowCurrent : carry r (i-(n+1)) = 1 := by omega
      have hHighCell :=
        (folded_carry_transition r W (i-(n+1)) hjW hr.2.2.2.1).2
      rw [hNine, hReflect, hIndex, hHighNext] at hHighCell
      have hHighCurrent : carry r (W-(i-(n+1))) = 1 := by omega
      simpa only [Nat.succ_eq_add_one] using And.intro hLowCurrent hHighCurrent
  intro s hs3 hsi
  have h := hRun (i-s) (by omega)
  have hIndex : i-(i-s) = s := by omega
  simpa only [hIndex] using h

theorem source35_nine_prefix_gives_zero_output
    (r : Nat → Nat) (W i : Nat)
    (hr : Admissible W r) (hG : carry r W = 1)
    (hi4 : 4 ≤ i) (hiW : i < W)
    (hNines : ∀ s, 3 ≤ s → s < i → r s = 9)
    (hLow : carry r i = 1) (hHigh : carry r (W-i) = 1) :
    (∀ j, 4 ≤ j → j < i → nextColumns r W j = 0) ∧
      (r i = 9 → nextColumns r W i = 0) := by
  have hPorts := nine_prefix_ports_from_right r W i hr (by omega) hiW
    hNines hLow hHigh
  have hZero : ∀ j, 4 ≤ j → j ≤ i → r j = 9 →
      nextColumns r W j = 0 := by
    intro j hj4 hji hNine
    have hjW : j < W := by omega
    obtain ⟨hLowJ, hHighJ⟩ := hPorts j (by omega) hji
    have hPrevious : r (j-1) = 9 := hNines (j-1) (by omega) (by omega)
    have hPreviousIndex : j-1+1 = j := by omega
    have hReflect : W-1-(j-1) = W-j := by omega
    have hDelay := folded_delay_update r W (j-1) (by omega) hr.2.2.2.1
    rw [hPreviousIndex, hPrevious, hReflect, hHighJ] at hDelay
    have hDelayZero : extended r W (W-j) = 0 := by omega
    have hEmission := folded_emission_overflow r W j hjW hG
    rw [hNine, hLowJ, hDelayZero] at hEmission
    omega
  constructor
  · intro j hj4 hji
    exact hZero j hj4 (by omega) (hNines j (by omega) hji)
  · intro hNine
    exact hZero i hi4 (by omega) hNine

theorem small_column_after_zero_next_profile
    (x : Nat → Nat) (L i : Nat)
    (hx : Admissible L x) (hNG : carry x L = 0)
    (hi0 : 0 < i) (hiL : i < L)
    (hPrevious : x (i-1) = 0)
    (hSmall : 1 ≤ x i ∧ x i ≤ 6) :
    carry x i = 0 ∧ carry x (i+1) = 0 ∧
      carry x (L-i) = 0 ∧ carry x (L-(i+1)) ≤ 1 ∧
      nextColumns x L i = 2*x i+carry x (L-(i+1)) ∧
      2 ≤ nextColumns x L i ∧ nextColumns x L i ≤ 13 := by
  have hPreviousIndex : i-1+1 = i := by omega
  have hPreviousBound := carry_bounded x L hx.2.2.1 (i-1) (by omega)
  have hPreviousCell :=
    (folded_carry_transition x L (i-1) (by omega) hx.2.2.2.1).1
  rw [hPreviousIndex, hPrevious] at hPreviousCell
  have hLow : carry x i = 0 := by omega
  have hLowCell := (folded_carry_transition x L i hiL hx.2.2.2.1).1
  rw [hLow] at hLowCell
  have hLowNext : carry x (i+1) = 0 := by omega
  have hReflect : L-1-i = L-(i+1) := by omega
  have hEpsilon := carry_bounded x L hx.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hHighCell := (folded_carry_transition x L i hiL hx.2.2.2.1).2
  rw [hReflect] at hHighCell
  have hHigh : carry x (L-i) = 0 := by omega
  have hEmission := next_column_no_overflow x L i hiL hx.2.2.2.1 hNG
  rw [hLow, hLowNext, hHigh, hReflect] at hEmission
  have hValue : nextColumns x L i = 2*x i+carry x (L-(i+1)) := by omega
  exact ⟨hLow, hLowNext, hHigh, hEpsilon, hValue, by omega, by omega⟩

#print axioms source35_nine_prefix_gives_zero_output
#print axioms small_column_after_zero_next_profile

end P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix

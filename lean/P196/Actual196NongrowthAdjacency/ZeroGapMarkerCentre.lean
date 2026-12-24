import P196.Foundations.LychrelDigitSums

/-! A first low marker cannot be the odd centre of the exact 9,9,10,9
predecessor family when its complete coefficient value is divisible by 11.
No actual-orbit reachability or all-time P196 conclusion is asserted. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem single_value (k a n : Nat) :
    value (fun i => if i = k then a else 0) n =
      if k < n then a * 10 ^ k else 0 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih]
    by_cases h : k < n
    · have hne : n ≠ k := by omega
      have hlt : k < n + 1 := by omega
      simp [h, hne, hlt]
    · by_cases he : n = k
      · subst n
        simp
      · have hnot : ¬ k < n + 1 := by omega
        simp [h, he, hnot]

private theorem nines_value (n : Nat) :
    value (fun _ => 9) n + 1 = 10 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value, Nat.pow_succ]
    omega

private theorem ten_pow_mod11 (n : Nat) :
    10 ^ n % 11 = if n % 2 = 0 then 1 else 10 := by
  have h := congrArg (fun x => x % 11) (AstraModular.ten_pow_mod99 n)
  change (10 ^ n % 99) % 11 =
    (if n % 2 = 0 then 1 else 10) % 11 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h
  by_cases hn : n % 2 = 0 <;> simpa [hn] using h

private theorem centred_value_not_dvd11 (q : Nat → Nat) (j : Nat)
    (hj : 4 ≤ j)
    (hs : ∀ i, i < 2 * j + 1 → q i = q (2 * j + 1 - 1 - i))
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hx : q j ≤ 8)
    (hnines : ∀ i, 4 ≤ i → i < j → q i = 9) :
    ¬ 11 ∣ value q (2 * j + 1) := by
  have hleft : ∀ i, i < j → q i = if i = 2 then 10 else 9 := by
    intro i hi
    by_cases hi4 : i < 4
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
    · have hi2 : i ≠ 2 := by omega
      simp [if_neg hi2, hnines i (by omega) hi]
  have hshape : ∀ i, i < 2 * j + 1 →
      q i + (if i = j then 9 - q j else 0) =
        (9 + (if i = 2 then 1 else 0)) +
          (if i = 2 * j - 2 then 1 else 0) := by
    intro i hi
    by_cases hij : i = j
    · subst i
      have hj2 : j ≠ 2 := by omega
      have hjr : j ≠ 2 * j - 2 := by omega
      simp [hj2, hjr] <;> omega
    · by_cases hil : i < j
      · have hir : i ≠ 2 * j - 2 := by omega
        simp only [if_neg hij, if_neg hir, Nat.add_zero]
        rw [hleft i hil]
        by_cases hi2 : i = 2 <;> simp [hi2]
      · let k := 2 * j - i
        have hkj : k < j := by dsimp [k]; omega
        have hrev : 2 * j + 1 - 1 - i = k := by dsimp [k]
        have hsym := hs i hi
        rw [hrev] at hsym
        have hi2 : i ≠ 2 := by omega
        have hk2 : k = 2 ↔ i = 2 * j - 2 := by dsimp [k]; omega
        simp only [if_neg hij, if_neg hi2, Nat.add_zero]
        rw [hsym, hleft k hkj]
        by_cases hk : k = 2
        · have hr := hk2.mp hk
          simp [hk, hr]
        · have hr : i ≠ 2 * j - 2 := fun h => hk (hk2.mpr h)
          simp [hk, hr]
  have hv := value_congr
    (fun i => q i + (if i = j then 9 - q j else 0))
    (fun i => (9 + (if i = 2 then 1 else 0)) +
      (if i = 2 * j - 2 then 1 else 0))
    (2 * j + 1) hshape
  simp only [value_add, single_value] at hv
  have hjlt : j < 2 * j + 1 := by omega
  have h2lt : 2 < 2 * j + 1 := by omega
  have hrlt : 2 * j - 2 < 2 * j + 1 := by omega
  simp only [if_pos hjlt, if_pos h2lt, if_pos hrlt, Nat.one_mul] at hv
  have hb : value (fun _ => 9) (2 * j + 1) % 11 = 9 := by
    have h := congrArg (fun x => x % 11) (nines_value (2 * j + 1))
    have hp := ten_pow_mod11 (2 * j + 1)
    have ho : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [if_neg ho] at hp
    change (value (fun _ => 9) (2 * j + 1) + 1) % 11 =
      10 ^ (2 * j + 1) % 11 at h
    rw [hp] at h
    omega
  have hrp : 10 ^ (2 * j - 2) % 11 = 1 := by
    have h := ten_pow_mod11 (2 * j - 2)
    have he : (2 * j - 2) % 2 = 0 := by omega
    simpa [he] using h
  intro hd
  have hzero : value q (2 * j + 1) % 11 = 0 :=
    Nat.mod_eq_zero_of_dvd hd
  have hm := congrArg (fun x => x % 11) hv
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hzero, hb, hrp,
    Nat.zero_add, Nat.reducePow, Nat.reduceMod] at hm
  have hpj := ten_pow_mod11 j
  by_cases he : j % 2 = 0
  · simp only [if_pos he] at hpj
    rw [hpj] at hm
    omega
  · simp only [if_neg he] at hpj
    rw [hpj] at hm
    omega

/-- The same first low marker lies strictly before any odd centre.
The complete coefficient-value divisibility premise is retained explicitly. -/
theorem first_low_marker_before_centre
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hj : 4 ≤ j) (hjL : j < L - 4)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hx : q j ≤ 8)
    (hnines : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hvalue : 11 ∣ value q L) :
    2 * j + 2 ≤ L := by
  have hleft : 2 * j < L := by
    by_cases hnot : 2 * j < L
    · exact hnot
    · exfalso
      have hk4 : 4 ≤ L - 1 - j := by omega
      have hkj : L - 1 - j < j := by omega
      have hsym := ha.2.2.2.1 j (by omega)
      have h9 := hnines (L - 1 - j) hk4 hkj
      omega
  have hne : L ≠ 2 * j + 1 := by
    intro he
    subst L
    exact centred_value_not_dvd11 q j hj ha.2.2.2.1
      h0 h1 h2 h3 hx hnines hvalue
  omega

#print axioms first_low_marker_before_centre

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre

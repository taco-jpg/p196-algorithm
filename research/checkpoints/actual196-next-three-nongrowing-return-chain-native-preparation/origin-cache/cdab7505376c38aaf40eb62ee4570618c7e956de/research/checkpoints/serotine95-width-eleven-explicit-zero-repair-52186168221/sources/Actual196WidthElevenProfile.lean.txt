import P196.Foundations.LychrelDigitSums

/-!
Actual orbit196 rows of decimal width eleven.

The accepted Foundation width bounds reduce every such row to clocks
15 through 33. A new closed nineteen-index certificate leaves only
clocks 19 and 20; canonical uniqueness then gives outer columns 6 and 13.
Consequently an actual row whose outer column is 2 cannot have width 11.

This is an actual-orbit bridge, not a local admissible-image obstruction.
The Root finite 0..22 calculation supplied the numeric hints. The existing
Foundation proofs are used through their public APIs. The decimal-digit
helper layout is literal reuse from the accepted finite-clock continuation.
No new monotonicity theorem or additional dependency is introduced.
This source is uncompiled; source review is separate from native acceptance.
-/

open DecimalDigits Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

namespace P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile

private def decimal_digit (n i : Nat) : Nat := (n / 10^i) % 10

private theorem decimal_digit_le (n i : Nat) : decimal_digit n i ≤ 9 := by
  have hmod : (n / 10^i) % 10 < 10 := Nat.mod_lt _ (by decide)
  dsimp only [decimal_digit]
  omega

private theorem orbit_from_three (t : Nat) :
    orbit 196 (3 + t) = orbit 7436 t := by
  rw [LychrelCertificates.orbit_add, Lychrel196.first_steps.2.2]

private theorem value_lt_ten_pow (d : Nat → Nat) :
    ∀ L : Nat, (∀ i : Nat, i < L → d i ≤ 9) → value d L < 10^L := by
  intro L
  induction L with
  | zero =>
      intro _hd
      change (0 : Nat) < 1
      decide
  | succ L ih =>
      intro hd
      have hprev := ih (fun i hi => hd i (by omega))
      have htop := hd L (by omega)
      have hmul := Nat.mul_le_mul_right (10^L) htop
      change value d L + d L * 10^L < 10^(L+1)
      rw [Nat.pow_succ]
      omega

private theorem canonical_width_eleven_bounds
    (n : Nat) (d : Nat → Nat) (hc : Canonical n d 11) :
    10000000000 ≤ n ∧ n < 100000000000 := by
  have hlead : 1 ≤ d 10 := by
    simpa only [Nat.reduceSub] using hc.2.2.1
  have hmul := Nat.mul_le_mul_right 10000000000 hlead
  have hl : 10000000000 ≤ value d 11 := by
    change 10000000000 ≤ value d 10 + d 10 * 10000000000
    omega
  have hu : value d 11 < 100000000000 :=
    value_lt_ten_pow d 11 hc.2.1
  simpa only [hc.2.2.2] using And.intro hl hu

/- New numeric-bound certificate, restricted to the nineteen possible clocks.
Its start is the accepted clock-three value; no accepted prefix proof is
reproved. The Lean certificate is not executed during source preparation. -/
set_option maxRecDepth 100000 in
private theorem finite_width_eleven_window :
    ∀ j : Fin 19,
      10000000000 ≤ orbit 7436 (12 + (j : Nat)) ∧
        orbit 7436 (12 + (j : Nat)) < 100000000000 →
      (j : Nat) = 4 ∨ (j : Nat) = 5 := by
  decide

private theorem orbit_nineteen :
    orbit 196 19 = 16403234045 :=
  (orbit_from_three 16).trans (by decide)

private theorem orbit_twenty :
    orbit 196 20 = 70446464506 :=
  (orbit_from_three 17).trans (by decide)

private theorem canonical_nineteen :
    Canonical 16403234045 (decimal_digit 16403234045) 11 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 16403234045 i

private theorem canonical_twenty :
    Canonical 70446464506 (decimal_digit 70446464506) 11 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 70446464506 i

private theorem canonical_outer_eq
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    columnSum d L 0 = columnSum e L 0 := by
  have hvalue : value d L = value e L :=
    hd.2.2.2.trans he.2.2.2.symm
  have hdigits := DecimalDigits.value_injective d e L hd.2.1 he.2.1 hvalue
  have hL : 0 < L := hd.1
  have hfirst : d 0 = e 0 := hdigits 0 hL
  have hlast : d (L - 1) = e (L - 1) := hdigits (L - 1) (by omega)
  simp only [columnSum, reflected, Nat.sub_zero, hfirst, hlast]

theorem actual196_width_eleven_profile
    (k : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d 11) :
    (k = 19 ∧ columnSum d 11 0 = 6) ∨
    (k = 20 ∧ columnSum d 11 0 = 13) := by
  have hlength := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit 196 k) d 11 hcanon
  obtain ⟨e, W, hcanonical, hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = 11 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W hcanonical).symm.trans hlength
  subst W
  have hklo : 15 ≤ k := by omega
  have hkhi : k ≤ 33 := by omega
  let j : Fin 19 := ⟨k - 15, by omega⟩
  have hclock : 3 + (12 + (j : Nat)) = k := by
    dsimp only [j]
    omega
  have hwindow :
      10000000000 ≤ orbit 7436 (12 + (j : Nat)) ∧
        orbit 7436 (12 + (j : Nat)) < 100000000000 := by
    rw [← orbit_from_three (12 + (j : Nat)), hclock]
    exact canonical_width_eleven_bounds (orbit 196 k) d hcanon
  have hj := finite_width_eleven_window j hwindow
  have hcases : k = 19 ∨ k = 20 := by
    dsimp only [j] at hj
    omega
  rcases hcases with rfl | rfl
  · have hc : Canonical 16403234045 d 11 := by
      simpa only [orbit_nineteen] using hcanon
    have houter := canonical_outer_eq 16403234045 d
      (decimal_digit 16403234045) 11 hc canonical_nineteen
    have hvalue : columnSum (decimal_digit 16403234045) 11 0 = 6 := by decide
    exact Or.inl ⟨rfl, houter.trans hvalue⟩
  · have hc : Canonical 70446464506 d 11 := by
      simpa only [orbit_twenty] using hcanon
    have houter := canonical_outer_eq 70446464506 d
      (decimal_digit 70446464506) 11 hc canonical_twenty
    have hvalue : columnSum (decimal_digit 70446464506) 11 0 = 13 := by decide
    exact Or.inr ⟨rfl, houter.trans hvalue⟩

theorem actual196_outer_two_width_ne_eleven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 2) :
    W ≠ 11 := by
  intro hW
  subst W
  rcases actual196_width_eleven_profile k d hcanon with ⟨_, houter⟩ | ⟨_, houter⟩
  · omega
  · omega

end P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile

#print axioms P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile.actual196_width_eleven_profile
#print axioms P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile.actual196_outer_two_width_ne_eleven

import P196.Direct196Nongrowth.NongrowthOddBlockModFour
import P196.Direct196Nongrowth.Original1110Canonical

/-!
# A literal original1110 member excluded by the actual-image obstruction

INACTIVE SOURCE DRAFT: compilation, same-object replay, and axiom audit
are pending. One fixed integer supplies the finite arithmetic facts.

The canonical digit function is n / 10^i % 10. Its complete profile is
[18] followed by twenty-two ones followed by [18]. The ordinary fourth
output is its first palindrome, and the source has the persistent modular
conditions. Nevertheless no complete admissible word of any width has
this profile as its actual successor.

The nonimage conclusion uses the physical mod-four theorem. An incoming
overflow is excluded by the actual outer18; the remaining incoming edge
has width24 and central odd/non9 length22. No orbit196 membership is claimed.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A nonempty part of the exact original1110 language satisfies the
modular conditions and first-hit condition but has no admissible actual
predecessor. The literal functions and every physical width are explicit. -/
theorem original1110_central22_nonimage_witness :
    let n : Nat := 910101010101010101010109
    let d : Nat → Nat := fun i => n / 10 ^ i % 10
    let r : Nat → Nat := fun i => if i = 0 ∨ i = 23 then 18 else 1
    Canonical n d 24 ∧
    (∀ i, i < 24 → columnSum d 24 i = r i) ∧
    n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
    Original1110Grammar r 24 ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
    Palindrome (orbit n 4) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧ nextWidth p U = 24 ∧
        ∀ i, i < 24 → nextColumns p U i = r i) := by
  let n : Nat := 910101010101010101010109
  let d : Nat → Nat := fun i => n / 10 ^ i % 10
  let r : Nat → Nat := fun i => if i = 0 ∨ i = 23 then 18 else 1
  have hcan : Canonical n d 24 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i _
      have hbound := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
      dsimp only [d]
      omega
    · dsimp [d, n]
      decide +kernel
    · dsimp [d, n]
      decide +kernel
  have hrepFin : ∀ i : Fin 24, columnSum d 24 i.val = r i.val := by
    dsimp [d, n, r]
    decide +kernel
  have hrep : ∀ i, i < 24 → columnSum d 24 i = r i := by
    intro i hi
    exact hrepFin ⟨i, hi⟩
  have hclock :
      carry r 24 = 1 ∧
      carry (nextColumns r 24) 25 = 1 ∧
      carry (nextColumns (nextColumns r 24) 25) 26 = 1 := by
    dsimp [r]
    decide +kernel
  have hfinite :
      n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
      (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
      Palindrome (orbit n 4) := by
    dsimp [n]
    decide +kernel
  have hgrammar : Original1110Grammar r 24 :=
    (canonical_three_overflows_fourth_palindrome_iff_original
      n d r 24 hcan hrep).mp
        ⟨hclock.1, hclock.2.1, hclock.2.2, hfinite.2.2.2.2⟩
  have hnonimage :
      ¬ (∃ (p : Nat → Nat) (U : Nat),
        Admissible U p ∧ nextWidth p U = 24 ∧
          ∀ i, i < 24 → nextColumns p U i = r i) := by
    rintro ⟨p, U, hp, hwidth, hcolumns⟩
    have hhead : nextColumns p U 0 = 18 := by
      simpa [r] using hcolumns 0 (by decide)
    have hng : carry p U = 0 := by
      by_cases hz : carry p U = 0
      · exact hz
      · have hbound := carry_bounded p U hp.2.2.1 U (Nat.le_refl U)
        have hone : carry p U = 1 := by omega
        have hemit := RunAncestry.next_overflow_zero p U hp hone
        omega
    have hU : U = 24 := by
      simpa only [nextWidth, hng, if_true] using hwidth
    have heven : ∀ j, j < 1 → nextColumns p U j % 2 = 0 := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [hhead]
      decide
    have hodd : ∀ j, 1 ≤ j → j < U - 1 →
        nextColumns p U j % 2 = 1 ∧ nextColumns p U j ≠ 9 := by
      intro j hjlo hjhi
      have hj24 : j < 24 := by omega
      have hr : r j = 1 := by
        dsimp only [r]
        rw [if_neg (by omega)]
      have hvalue := hcolumns j hj24
      rw [hr] at hvalue
      rw [hvalue]
      decide
    have hmod := nongrowth_central_odd_block_mod_four
      p U 1 hp hng (by omega) heven hodd
    rw [hU] at hmod
    omega
  exact ⟨hcan, hrep, hfinite.1, hfinite.2.1, hfinite.2.2.1,
    hgrammar, hfinite.2.2.2.1, hfinite.2.2.2.2, hnonimage⟩

#print axioms original1110_central22_nonimage_witness

end Direct196Nongrowth

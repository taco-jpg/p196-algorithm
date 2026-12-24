import P196.Direct196Nongrowth.NongrowthOddCountParity
import P196.Direct196Nongrowth.Original1110Canonical

/-!
# A noncontiguous original1110 member excluded by image parity

INACTIVE SOURCE DRAFT: strict compilation, replay, and axiom audit pending.

The one literal seed has width26 profile
[18] ++ 1^11 ++ [0,0] ++ 1^11 ++ [18]. Its first half has eleven odd
coefficients and no coefficient is nine. Its actual1110 clock and first
palindrome at time4 are literal checks.

Every nonempty reflected central interval contains a central zero.
The earlier central odd-block theorem cannot supply this exclusion.
Only the new half-count parity theorem proves the nonimage conclusion,
after deriving actual incoming nongrowth and the same width26.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A complete literal noncontiguous class member with no predecessor
of any admissible width. No actual196 membership is asserted. -/
theorem original1110_noncontiguous_nonimage_witness :
    let n : Nat := 91010101010100010101010109
    let d : Nat → Nat := fun i => n / 10 ^ i % 10
    let r : Nat → Nat := fun i =>
      if i = 0 ∨ i = 25 then 18 else if i = 12 ∨ i = 13 then 0 else 1
    Canonical n d 26 ∧
    (∀ i, i < 26 → columnSum d 26 i = r i) ∧
    n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
    (carry r 26 = 1 ∧
      carry (nextColumns r 26) 27 = 1 ∧
      carry (nextColumns (nextColumns r 26) 27) 28 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 26) 27) 28) 29 = 0) ∧
    Original1110Grammar r 26 ∧
    (List.range 5).map (orbit n) =
      [n,181111111111100111111111128,1002222222222101222222222309,
       10034444444443113444444444310,11378888888874247888888887311] ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
    Palindrome (orbit n 4) ∧
    (∀ i, i < 26 → r i ≠ 9) ∧
    oddCoefficientCount r 13 = 11 ∧
    (∀ a, 2 * a < 26 →
      ¬ (∀ j, a ≤ j → j < 26 - a → r j % 2 = 1)) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧ nextWidth p U = 26 ∧
        ∀ i, i < 26 → nextColumns p U i = r i) := by
  let n : Nat := 91010101010100010101010109
  let d : Nat → Nat := fun i => n / 10 ^ i % 10
  let r : Nat → Nat := fun i =>
    if i = 0 ∨ i = 25 then 18 else if i = 12 ∨ i = 13 then 0 else 1
  have hcan : Canonical n d 26 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i _
      have hbound := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
      dsimp only [d]
      omega
    · dsimp [d, n]
      decide +kernel
    · dsimp [d, n]
      decide +kernel
  have hrepFin : ∀ i : Fin 26, columnSum d 26 i.val = r i.val := by
    dsimp [d, n, r]
    decide +kernel
  have hrep : ∀ i, i < 26 → columnSum d 26 i = r i := by
    intro i hi
    exact hrepFin ⟨i, hi⟩
  have hclock :
      carry r 26 = 1 ∧
      carry (nextColumns r 26) 27 = 1 ∧
      carry (nextColumns (nextColumns r 26) 27) 28 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 26) 27) 28) 29 = 0 := by
    have hr : Admissible 26 r :=
      NormalizationBridge.admissible_congr 26 (columnSum d 26) r
        (NormalizationBridge.canonical_admissible n d 26 hcan) hrep
    have hr0 : r 0 = 18 := by decide
    have hr1 : r 1 = 1 := by decide
    have hlastBit := carry_bounded r 26 hr.2.2.1 25 (by decide)
    have hfirst : carry r 26 = 1 := by
      have htop := RunAncestry.carry_top r 26 hr
      rw [hr0] at htop
      omega
    let q : Nat → Nat := nextColumns r 26
    have hq : Admissible 27 q := by
      simpa only [nextWidth, hfirst, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next r 26 hr
    have hq0 : q 0 = 9 := by
      simpa only [q, hr0] using
        RunAncestry.next_overflow_zero r 26 hr hfirst
    have hlow : carry r 1 = 1 := by
      simpa only [DecimalDigits.carry, hr0, Nat.add_zero] using
        (show (18 : Nat) / 10 = 1 from by decide)
    have hq1 : 10 ≤ q 1 := by
      have hemit := RunAncestry.next_overflow_pos r 26 1 hr hfirst
        (by decide) (by decide)
      change q 1 = (r 1 + carry r 1) % 10 +
        (r 0 + carry r 25) % 10 at hemit
      rw [hr1, hr0, hlow] at hemit
      omega
    have hsecond : carry q 27 = 1 :=
      (nine_high_prefix_forces_overflow q 27 hq (by decide) hq0 hq1).2
    let s : Nat → Nat := nextColumns q 27
    have hs : Admissible 28 s := by
      simpa only [nextWidth, hsecond, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next q 27 hq
    have hs0 : s 0 = 10 := by
      simpa only [s, hq0] using
        RunAncestry.next_overflow_zero q 27 hq hsecond
    have hthird : carry s 28 = 1 := by
      have hbit := carry_bounded s 28 hs.2.2.1 27 (by decide)
      have htop := RunAncestry.carry_top s 28 hs
      rw [hs0] at htop
      omega
    let u : Nat → Nat := nextColumns s 28
    have hu : Admissible 29 u := by
      simpa only [nextWidth, hthird, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next s 28 hs
    have hu0 : u 0 = 1 := by
      simpa only [u, hs0] using
        RunAncestry.next_overflow_zero s 28 hs hthird
    have hfourth : carry u 29 = 0 :=
      NormalizationBridge.outer_small_no_overflow u 29 hu (by omega)
    exact ⟨hfirst, hsecond, hthird, hfourth⟩
  have hfinite :
      n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
      (List.range 5).map (orbit n) =
        [n,181111111111100111111111128,1002222222222101222222222309,
         10034444444443113444444444310,11378888888874247888888887311] ∧
      (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
      Palindrome (orbit n 4) := by
    dsimp [n]
    decide +kernel
  obtain ⟨h11, h9, h3, htrace, hfirst, hpal⟩ := hfinite
  have hgrammar : Original1110Grammar r 26 :=
    (canonical_three_overflows_fourth_palindrome_iff_original
      n d r 26 hcan hrep).mp
        ⟨hclock.1, hclock.2.1, hclock.2.2.1, hpal⟩
  have hnine : ∀ i, i < 26 → r i ≠ 9 := by
    intro i _
    dsimp only [r]
    split
    · decide
    · split <;> decide
  have hcount : oddCoefficientCount r 13 = 11 := by
    dsimp [r]
    decide +kernel
  have hnocentral : ∀ a, 2 * a < 26 →
      ¬ (∀ j, a ≤ j → j < 26 - a → r j % 2 = 1) := by
    intro a ha hall
    have hzero := hall 12 (by omega) (by omega)
    have hr12 : r 12 = 0 := by decide
    rw [hr12] at hzero
    omega
  have hnonimage :
      ¬ (∃ (p : Nat → Nat) (U : Nat),
        Admissible U p ∧ nextWidth p U = 26 ∧
          ∀ i, i < 26 → nextColumns p U i = r i) := by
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
    have hU : U = 26 := by
      simpa only [nextWidth, hng, if_true] using hwidth
    subst U
    have hn' : ∀ j, j < 2 * 13 → nextColumns p (2 * 13) j ≠ 9 := by
      intro j hj
      change nextColumns p 26 j ≠ 9
      rw [hcolumns j (by omega)]
      exact hnine j (by omega)
    have hparity := nongrowth_even_width_odd_count p 13 hp hng hn'
    have hcongr : ∀ k, k ≤ 13 →
        oddCoefficientCount (nextColumns p 26) k =
          oddCoefficientCount r k := by
      intro k
      induction k with
      | zero =>
          intro _
          rfl
      | succ k ih =>
          intro hk
          have hprevious := ih (by omega)
          have hpoint := hcolumns k (by omega)
          simp only [oddCoefficientCount, hprevious, hpoint]
    change oddCoefficientCount (nextColumns p 26) 13 % 2 = 0 at hparity
    rw [hcongr 13 (by omega), hcount] at hparity
    omega
  exact ⟨hcan, hrep, h11, h9, h3, hclock, hgrammar, htrace,
    hfirst, hpal, hnine, hcount, hnocentral, hnonimage⟩

#print axioms Direct196Nongrowth.original1110_noncontiguous_nonimage_witness

end Direct196Nongrowth

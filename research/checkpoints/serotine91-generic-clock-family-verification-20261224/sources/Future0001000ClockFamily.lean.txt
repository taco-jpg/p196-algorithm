import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! The SAME numeric future family for any requested prefix length.
Extracted from the existing dimension-general proof, without finite incoming tables. -/
namespace P196.Direct196Nongrowth.Future0001000ClockFamily
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Clock0001000 (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 0 ∧
  carry (nextColumns q L) L = 0 ∧
  carry (nextColumns (nextColumns q L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns q L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns q L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns q L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns q L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0

private theorem iter_width_ge (q : Nat → Nat) (L i : Nat) :
    L ≤ (iterPairs q L i).1 := by
  induction i with
  | zero => exact Nat.le_refl L
  | succ i ih =>
      change L ≤ nextWidth (iterPairs q L i).2 (iterPairs q L i).1
      unfold nextWidth
      split <;> omega

/-- The same numeric construction works for every retained prefix length. -/
theorem numeric_clock_family
    (n t k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : k ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → k ≤ W i) ∧
      (∀ i : Nat, i < k → columnSum (D 6) (W 6) i ≤ 9) := by
  classical
  have hex : ∀ i : Nat, ∃ e : Nat → Nat,
      Canonical (orbit n (t + i)) e (iterPairs (columnSum d L) L i).1 ∧
      (∀ j : Nat, j < (iterPairs (columnSum d L) L i).1 →
        columnSum e (iterPairs (columnSum d L) L i).1 j =
          (iterPairs (columnSum d L) L i).2 j) := by
    intro i
    obtain ⟨e,he,hr⟩ := iterPairs_representation
      (orbit n t) d (columnSum d L) L i hd (fun _ _ => rfl)
    refine ⟨e,?_,hr⟩
    simpa only [LychrelCertificates.orbit_add] using he
  let E : Nat → Nat → Nat := fun i => Classical.choose (hex i)
  have hE : ∀ i : Nat,
      Canonical (orbit n (t + i)) (E i) (iterPairs (columnSum d L) L i).1 ∧
      (∀ j : Nat, j < (iterPairs (columnSum d L) L i).1 →
        columnSum (E i) (iterPairs (columnSum d L) L i).1 j =
          (iterPairs (columnSum d L) L i).2 j) :=
    fun i => Classical.choose_spec (hex i)
  let D : Nat → Nat → Nat := fun i => if i = 0 then d else E i
  let W : Nat → Nat := fun i => (iterPairs (columnSum d L) L i).1
  have hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n (t + i)) (D i) (W i) := by
    intro i _hi
    by_cases hi0 : i = 0
    · subst i
      simpa only [D,W,iterPairs,if_pos rfl,Nat.add_zero] using hd
    · simpa only [D,W,if_neg hi0] using (hE i).1
  have hr : ∀ i j : Nat, j < W i →
      columnSum (D i) (W i) j = (iterPairs (columnSum d L) L i).2 j := by
    intro i j hj
    by_cases hi0 : i = 0
    · subst i
      rfl
    · simpa only [D,W,if_neg hi0] using (hE i).2 j hj
  have hw : ∀ i : Nat, i ≤ 6 → k ≤ W i := by
    intro i _hi
    exact Nat.le_trans hL (iter_width_ge (columnSum d L) L i)
  rcases hclock with ⟨hcU,hcT,hcR,hg,h0,h1,h2⟩
  have hlast :
      carry (iterPairs (columnSum d L) L 6).2
        (iterPairs (columnSum d L) L 6).1 = 0 := by
    simpa only [iterPairs,nextWidth,hcU,hcT,hcR,hg,h0,h1,
      Nat.one_ne_zero,if_true,if_false] using h2
  have hcarry : carry (columnSum (D 6) (W 6)) (W 6) = 0 :=
    (carry_congr_upto (columnSum (D 6) (W 6))
      (iterPairs (columnSum d L) L 6).2 (W 6) (hr 6)
      (W 6) (Nat.le_refl (W 6))).trans hlast
  have hc6 := hc 6 (by decide)
  have hstep : step (value (D 6) (W 6)) = orbit n (t + 7) := by
    rw [hc6.2.2.2]
    change orbit n ((t + 6) + 1) = orbit n (t + 7)
    exact congrArg (orbit n) (by omega)
  have hpal6 : Palindrome (step (value (D 6) (W 6))) := by
    rw [hstep]
    exact hpal
  have hsmall := (step_palindrome_iff_no_overflow (D 6) (W 6)
    hc6.1 hc6.2.1 hc6.2.2.1 hcarry).mp hpal6
  refine ⟨D,W,?_,rfl,hc,hw,?_⟩
  · simp only [D,if_pos rfl]
  · intro i hi
    exact hsmall i (by have := hw 6 (by decide); omega)

#print axioms numeric_clock_family
end P196.Direct196Nongrowth.Future0001000ClockFamily

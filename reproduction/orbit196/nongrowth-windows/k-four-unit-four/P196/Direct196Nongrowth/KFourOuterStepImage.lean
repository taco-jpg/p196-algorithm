import P196.Prefixes.Decimal196.Prefix739.PalindromeBridge

/-!
The two generic public image lemmas are extracted from the frozen
KFourPositiveIncomingImage source 1365944e. Their complete public types
and proof text are retained, with one explicit local projection of
Canonical width positivity. No family theorem is imported or assumed.
SOURCE_ONLY_UNCOMPILED. This extraction is not a new image theorem.
-/
namespace Direct196Nongrowth.KFourOuterStepImage

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false

/-- In the nongrowing case, the leading result digit is the units digit
or its successor. Both digits belong to the same canonical target. -/
theorem nongrowing_outer_digits
    (n N L W : Nat) (d e : Nat → Nat)
    (hs : Canonical n d L) (ht : Canonical N e W)
    (hstep : step n=N) (hng : carry (columnSum d L) L=0) :
    e (W-1)=e 0 ∨ e (W-1)=e 0+1 := by
  have hL : 0 < L := hs.1
  have hn : Canonical N (output (columnSum d L)) L := by
    rw [← hstep]
    exact canonical_next_no_overflow n d L hs hng
  obtain ⟨hwidth, hdigits⟩ := canonical_unique hn ht
  subst W
  have hsymmetric := columnSum_symmetric d L 0 hs.1
  simp only [Nat.sub_zero] at hsymmetric
  have htop := column_equation (columnSum d L) (L-1)
  have hlast : L-1+1=L := by omega
  rw [hlast, hng, Nat.mul_zero, Nat.add_zero, ← hsymmetric] at htop
  have hbound := output_bounded (columnSum d L) (L-1)
  have hq : columnSum d L 0≤9 := by omega
  have hlow : output (columnSum d L) 0=columnSum d L 0 := by
    simp only [output, carry, Nat.add_zero, Nat.mod_eq_of_lt (by omega : columnSum d L 0<10)]
  have hc := carry_bounded (columnSum d L) L
    (columnSum_bounded d L hs.2.1) (L-1) (by omega)
  have hzero := hdigits 0 hs.1
  have hlead := hdigits (L-1) (by omega)
  rw [hlow] at hzero
  have hcases : carry (columnSum d L) (L-1)=0 ∨
      carry (columnSum d L) (L-1)=1 := by omega
  rcases hcases with hc | hc
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A canonical target with lead greater than one, but neither permitted
nongrowing outer pair, is not the image of any ordinary reverse-add step.
The zero source is handled explicitly. -/
theorem leading_units_image_obstruction
    (N W : Nat) (e : Nat → Nat) (ht : Canonical N e W)
    (hlead : 1<e (W-1))
    (hpair : e (W-1)≠e 0 ∧ e (W-1)≠e 0+1) :
    ∀ n, step n≠N := by
  intro n hstep
  cases n with
  | zero =>
      have hzero : step 0=0 := by decide
      have hpos := value_positive e W ht.1 ht.2.2.1
      rw [ht.2.2.2] at hpos
      omega
  | succ n =>
      obtain ⟨d, L, hs⟩ := canonical_exists (n+1) (by omega)
      have hng := no_overflow_of_target_leading_gt_one hs ht hstep hlead
      rcases nongrowing_outer_digits (n+1) N L W d e hs ht hstep hng with h | h
      · exact hpair.1 h
      · exact hpair.2 h

#print axioms nongrowing_outer_digits
#print axioms leading_units_image_obstruction

end Direct196Nongrowth.KFourOuterStepImage

import P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition
import P196.Direct196History100.Criterion
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
SOURCE_ONLY_UNCOMPILED. Two exact incoming maps at the head13 boundary.
Both the nongrowing head3/reflected-inlet0 arm and the growing head15
arm are retained. The two fixed arbitrary-seed certificates refute a
generic exclusion from two maps, full SourceGuard, clock100 and relative
first-hit alone. No actual196 occurrence or late head13 exclusion is claimed.

The prescribed48-digit fixture matches late scalar residues but its
oldest prefix is absent from the accepted FwdW3 set. Its two successors
have accepted prefixes. This failure is preserved, not repaired by a search.
The final lemma answers only the immediate nongrowing [6,8,7,15] boundary.
-/
namespace Direct196Nongrowth.TwoEntryTwoAncestorBoundary

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

theorem head_six_image_modes
    (a b H L : Nat) (h p : Nat → Nat)
    (hh : Canonical a h H) (hp : Canonical b p L)
    (hstep : step a = b) (h6 : columnSum p L 0 = 6) :
    ((H = L ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (L - 1) = 3) ∨
    (L = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (L - 1) = 1)) := by
  have hm := canonical_step_digits a b H L h p hh hp hstep
  have ha := NormalizationBridge.canonical_admissible a h H hh
  have hnext : nextColumns (columnSum h H) H 0 = 6 :=
    (hm.columns 0 hp.1).trans h6
  have hb : carry (columnSum h H) (H - 1) ≤ 1 :=
    hm.carry_bounds (H - 1) (by omega)
  have hc0 : carry (columnSum h H) 0 = 0 := rfl
  have hc1 : carry (columnSum h H) 1 = columnSum h H 0 / 10 := by
    simp [carry]
  have htop := (folded_carry_transition (columnSum h H) H 0 hh.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at htop
  rcases hm.digits with ⟨hc, hW, hd⟩ | ⟨hc, hW, hd⟩
  · have hcz : carry (columnSum h H) 1 = 0 := by
      rw [hc] at htop
      omega
    have he := next_column_no_overflow (columnSum h H) H 0 hh.1 ha.2.2.2.1 hc
    simp only [Nat.zero_add, Nat.sub_zero, hc0, hcz, hc,
      Nat.add_zero, Nat.mul_zero] at he
    have hq : columnSum h H 0 = 3 := by omega
    have hback : carry (columnSum h H) (H - 1) = 0 := by omega
    have hlo := hd 0 hh.1
    change (columnSum h H 0 + carry (columnSum h H) 0) % 10 = p 0 at hlo
    rw [hq, hc0] at hlo
    have hsym := columnSum_symmetric h H 0 hh.1
    simp only [Nat.sub_zero] at hsym
    have hqh : columnSum h H (H - 1) = 3 := hsym.symm.trans hq
    have hhi := hd (H - 1) (by omega)
    change (columnSum h H (H - 1) + carry (columnSum h H) (H - 1)) % 10 =
      p (H - 1) at hhi
    rw [hqh, hback] at hhi
    have hp0 : p 0 = 3 := by omega
    have hpTop : p (L - 1) = 3 := by
      rw [hW]
      omega
    exact Or.inl ⟨hW.symm, hc, hq, hback, hp0, hpTop⟩
  · rw [hc] at htop
    have he := next_column_overflow_outer (columnSum h H) H hh.1 hc
    rw [hnext, hc1] at he
    have hqbound := ha.2.2.1 0 hh.1
    have hq : columnSum h H 0 = 15 := by omega
    have hlo : output (columnSum h H) 0 = p 0 := by
      simpa only [extended, if_pos hh.1] using hd 0 (by omega)
    change (columnSum h H 0 + carry (columnSum h H) 0) % 10 = p 0 at hlo
    rw [hq, hc0] at hlo
    have hp0 : p 0 = 5 := by omega
    have hhi : carry (columnSum h H) H = p H := by
      simpa only [extended, Nat.lt_irrefl, if_false] using hd H (by omega)
    have hpTop : p (L - 1) = 1 := by
      rw [hW]
      simpa only [Nat.add_sub_cancel] using hhi.symm.trans hc
    exact Or.inr ⟨hW, hc, hq, hp0, hpTop⟩

theorem actual_head_thirteen_two_ancestors
    (t L : Nat) (g : Nat → Nat)
    (ht : 2 ≤ t) (hg : Canonical (orbit 196 t) g L)
    (h13 : columnSum g L 0 = 13) :
    ∃ p P h H,
      Canonical (orbit 196 (t - 1)) p P ∧
      Canonical (orbit 196 (t - 2)) h H ∧
      P = L ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P L ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1)) := by
  obtain ⟨p, P, hp, hPL, hpn, hp6, hpback, _hcols⟩ :=
    TwoEntryHeadThirteenTransition.actual_head_thirteen_predecessor
      t L g (by omega) hg h13
  obtain ⟨h, H, hh0, _hHP, _hcolumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (t - 1) P p (by omega) hp
  have hh : Canonical (orbit 196 (t - 2)) h H := by
    have he : t - 1 - 1 = t - 2 := by omega
    simpa only [he] using hh0
  have hHP : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
    have he : t - 2 + 1 = t - 1 := by omega
    simpa only [he] using
      (show step (orbit 196 (t - 2)) = orbit 196 (t - 2 + 1) from rfl)
  have hPG : step (orbit 196 (t - 1)) = orbit 196 t := by
    have he : t - 1 + 1 = t := by omega
    simpa only [he] using
      (show step (orbit 196 (t - 1)) = orbit 196 (t - 1 + 1) from rfl)
  have hmapHP := canonical_step_digits
    (orbit 196 (t - 2)) (orbit 196 (t - 1)) H P h p hh hp hHP
  have hmapPG := canonical_step_digits
    (orbit 196 (t - 1)) (orbit 196 t) P L p g hp hg hPG
  have hmodes := head_six_image_modes
    (orbit 196 (t - 2)) (orbit 196 (t - 1)) H P h p hh hp hHP hp6
  exact ⟨p, P, h, H, hp, hh, hPL, hpn, hp6, hpback, hmapHP, hmapPG, hmodes⟩

def FixedTwoAncestorBoundary (a b c H P G : Nat) (h p g : Nat → Nat) : Prop :=
  Canonical a h H ∧ Canonical b p P ∧ Canonical c g G ∧
  step a = b ∧ step b = c ∧
  SameIncomingDigits h p H P ∧ SameIncomingDigits p g P G ∧
  carry (columnSum h H) H = 1 ∧ columnSum h H 0 = 15 ∧
  carry (columnSum p P) P = 0 ∧ columnSum p P 0 = 6 ∧
  carry (columnSum p P) (P - 1) = 1 ∧ p 0 = 5 ∧ p (P - 1) = 1 ∧
  carry (columnSum g G) G = 1 ∧
  carry (nextColumns (columnSum g G) G) (G + 1) = 0 ∧
  carry (nextColumns (nextColumns (columnSum g G) G) (G + 1)) (G + 1) = 0 ∧
  columnSum g G 0 = 13 ∧ Direct196History100.SourceGuard (columnSum g G) G ∧
  (∀ j, j < 5 → ¬ Palindrome (orbit a j)) ∧ Palindrome (orbit a 5) ∧
  (∀ j, j < 3 → ¬ Palindrome (orbit c j)) ∧ Palindrome (orbit c 3)

def smallHDigit (i : Nat) : Nat := ([6,3,3,9] : List Nat).getD i 0

def smallPDigit (i : Nat) : Nat := ([5,7,6,5,1] : List Nat).getD i 0

def smallGDigit (i : Nat) : Nat := ([6,2,3,3,7] : List Nat).getD i 0

def largeHDigit (i : Nat) : Nat := ([6,3,2,3,2,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,4,3,3,9] : List Nat).getD i 0

def largePDigit (i : Nat) : Nat := ([5,7,5,7,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,7,5,6,5,1] : List Nat).getD i 0

def largeGDigit (i : Nat) : Nat := ([6,2,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,7] : List Nat).getD i 0

private theorem small_h_canonical : Canonical 9336 smallHDigit 4 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 4, smallHDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem small_p_canonical : Canonical 15675 smallPDigit 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 5, smallPDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem small_g_canonical : Canonical 73326 smallGDigit 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 5, smallGDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem large_h_canonical : Canonical 933433133333333333333333333333333333333335323236 largeHDigit 48 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 48, largeHDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem large_p_canonical : Canonical 1565756666666666666666666666666666666666666657575 largePDigit 49 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 49, largePDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem large_g_canonical : Canonical 7323323333333333333333333333333333333333333233226 largeGDigit 49 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 49, largeGDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

theorem small_certificate :
    FixedTwoAncestorBoundary 9336 15675
      73326 4 5 5 smallHDigit smallPDigit smallGDigit := by
  have hh := small_h_canonical
  have hp := small_p_canonical
  have hg := small_g_canonical
  have hHP : step 9336 = 15675 := by decide
  have hPG : step 15675 = 73326 := by decide
  have mapHP := canonical_step_digits
    9336 15675 4 5 smallHDigit smallPDigit hh hp hHP
  have mapPG := canonical_step_digits
    15675 73326 5 5 smallPDigit smallGDigit hp hg hPG
  have hclock :
      carry (columnSum smallGDigit 5) 5 = 1 ∧
      carry (nextColumns (columnSum smallGDigit 5) 5) 6 = 0 ∧
      carry (nextColumns (nextColumns (columnSum smallGDigit 5) 5) 6) 6 = 0 := by
    decide
  have hfirstH : ∀ j, j < 5 → ¬ Palindrome (orbit 9336 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpalH : Palindrome (orbit 9336 5) := by decide
  have hfirstG : ∀ j, j < 3 → ¬ Palindrome (orbit 73326 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have hpalG : Palindrome (orbit 73326 3) := by decide
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      73326 5 smallGDigit hg hclock.1 hclock.2.1 hclock.2.2).mp hpalG
  exact ⟨hh, hp, hg, hHP, hPG, mapHP, mapPG,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hclock.1, hclock.2.1, hclock.2.2, by decide, hguard,
    hfirstH, hpalH, hfirstG, hpalG⟩

theorem large_certificate :
    FixedTwoAncestorBoundary 933433133333333333333333333333333333333335323236 1565756666666666666666666666666666666666666657575
      7323323333333333333333333333333333333333333233226 48 49 49 largeHDigit largePDigit largeGDigit := by
  have hh := large_h_canonical
  have hp := large_p_canonical
  have hg := large_g_canonical
  have hHP : step 933433133333333333333333333333333333333335323236 = 1565756666666666666666666666666666666666666657575 := by decide
  have hPG : step 1565756666666666666666666666666666666666666657575 = 7323323333333333333333333333333333333333333233226 := by decide
  have mapHP := canonical_step_digits
    933433133333333333333333333333333333333335323236 1565756666666666666666666666666666666666666657575 48 49 largeHDigit largePDigit hh hp hHP
  have mapPG := canonical_step_digits
    1565756666666666666666666666666666666666666657575 7323323333333333333333333333333333333333333233226 49 49 largePDigit largeGDigit hp hg hPG
  have hclock :
      carry (columnSum largeGDigit 49) 49 = 1 ∧
      carry (nextColumns (columnSum largeGDigit 49) 49) 50 = 0 ∧
      carry (nextColumns (nextColumns (columnSum largeGDigit 49) 49) 50) 50 = 0 := by
    decide
  have hfirstH : ∀ j, j < 5 → ¬ Palindrome (orbit 933433133333333333333333333333333333333335323236 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpalH : Palindrome (orbit 933433133333333333333333333333333333333335323236 5) := by decide
  have hfirstG : ∀ j, j < 3 → ¬ Palindrome (orbit 7323323333333333333333333333333333333333333233226 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have hpalG : Palindrome (orbit 7323323333333333333333333333333333333333333233226 3) := by decide
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      7323323333333333333333333333333333333333333233226 49 largeGDigit hg hclock.1 hclock.2.1 hclock.2.2).mp hpalG
  exact ⟨hh, hp, hg, hHP, hPG, mapHP, mapPG,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hclock.1, hclock.2.1, hclock.2.2, by decide, hguard,
    hfirstH, hpalH, hfirstG, hpalG⟩

theorem large_scalar_and_prefix_boundary :
    933433133333333333333333333333333333333335323236 % 99 = 44 ∧
    1565756666666666666666666666666666666666666657575 % 99 = 88 ∧
    7323323333333333333333333333333333333333333233226 % 99 = 77 ∧
    13546646666666666666666666666666666666666666466463 % 99 = 55 ∧
    50013113333333333333333333333333333333333331130994 % 99 = 11 ∧
    99916226666666666666666666666666666666666662261999 % 99 = 22 ∧
    wordPrefix (columnSum largeHDigit 48) 3 = [15,6,5] ∧
    wordPrefix (columnSum largePDigit 49) 3 = [6,12,11] ∧
    wordPrefix (columnSum largeGDigit 49) 3 = [13,5,4] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largeHDigit 48) 3) ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largePDigit 49) 3) ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largeGDigit 49) 3) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem nongrowing_68715_boundary
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hc : carry q L = 0) (hroom : 3 < L)
    (h0 : q 0 = 6) (h1 : q 1 = 8) (h2 : q 2 = 7) (h3 : q 3 = 15) :
    nextColumns q L 0 = 12 ∧ nextColumns q L 1 = 16 ∧
    nextColumns q L 2 = 15 ∧
    (nextColumns q L 3 = 10 ∨ nextColumns q L 3 = 11) ∧
    ¬ Direct196History100.AllowedPair (nextColumns q L 2) (nextColumns q L 3) := by
  have c0 : carry q 0 = 0 := rfl
  have c1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [h0]
  have c2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [h1, c1]
  have c3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [h2, c2]
  have c4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [h3, c3]
  have b4 : carry q (L - 4) ≤ 1 :=
    carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  have x3 : L - 1 - 3 = L - 4 := by omega
  have x2 : L - 1 - 2 = L - 3 := by omega
  have x1 : L - 1 - 1 = L - 2 := by omega
  have t3 := (folded_carry_transition q L 3 hroom ha.2.2.2.1).2
  rw [x3, h3] at t3
  have b3 : carry q (L - 3) = 1 := by omega
  have t2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [x2, h2, b3] at t2
  have b2 : carry q (L - 2) = 0 := by omega
  have t1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [x1, h1, b2] at t1
  have b1 : carry q (L - 1) = 0 := by omega
  have e0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add, Nat.sub_zero, c0, c1, hc,
    Nat.add_zero, Nat.mul_zero] at e0
  rw [h0, b1] at e0
  have n0 : nextColumns q L 0 = 12 := by omega
  have e1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  change nextColumns q L 1 + 10 * (carry q 2 + carry q (L - 1)) =
    2 * q 1 + carry q 1 + carry q (L - 1 - 1) at e1
  rw [x1, c2, b1, h1, c1, b2] at e1
  have n1 : nextColumns q L 1 = 16 := by omega
  have e2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  change nextColumns q L 2 + 10 * (carry q 3 + carry q (L - 2)) =
    2 * q 2 + carry q 2 + carry q (L - 1 - 2) at e2
  rw [x2, c3, b2, h2, c2, b3] at e2
  have n2 : nextColumns q L 2 = 15 := by omega
  have e3 := next_column_no_overflow q L 3 hroom ha.2.2.2.1 hc
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L - 3)) =
    2 * q 3 + carry q 3 + carry q (L - 1 - 3) at e3
  rw [x3, c4, b3, h3, c3] at e3
  have n3 : nextColumns q L 3 = 10 ∨ nextColumns q L 3 = 11 := by omega
  have bad : ¬ Direct196History100.AllowedPair
      (nextColumns q L 2) (nextColumns q L 3) := by
    rcases n3 with h | h
    · rw [n2, h]
      decide
    · rw [n2, h]
      decide
  exact ⟨n0, n1, n2, n3, bad⟩

#print axioms head_six_image_modes
#print axioms actual_head_thirteen_two_ancestors
#print axioms FixedTwoAncestorBoundary
#print axioms smallHDigit
#print axioms smallPDigit
#print axioms smallGDigit
#print axioms largeHDigit
#print axioms largePDigit
#print axioms largeGDigit
#print axioms small_certificate
#print axioms large_certificate
#print axioms large_scalar_and_prefix_boundary
#print axioms nongrowing_68715_boundary

end Direct196Nongrowth.TwoEntryTwoAncestorBoundary

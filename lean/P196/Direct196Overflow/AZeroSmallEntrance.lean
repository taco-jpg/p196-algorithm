import P196.Direct196Overflow.AZeroTripleHistory

/-!
The remaining small entrance1,0,11 has a unique physical source prefix
10,9,1 with overflow. Its genuine after-three low carry and reflected
delay bound every fourth emitted coefficient by11.
-/
namespace Direct196Overflow.AZeroSmallEntrance

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem zero_succ_output_source (a b : Nat)
    (ha : a ≤ 18) (he : 0 = (a + 1) % 10 + b) : a = 9 := by
  have hm : (a + 1) % 10 = 0 := by omega
  have hd : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  rcases hd with hzero | hone
  · omega
  · omega

/-- All ports belong to the same complete admissible source. -/
theorem one_zero_eleven_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 0)
    (h2 : nextColumns q L 2 = 11) :
    DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [10,9,1] ∧
      DecimalDigits.carry q 3 = 0 ∧
      extended q L (L - 3) = 1 + DecimalDigits.carry q (L - 3) := by
  have hpositive := ha.2.1
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hbL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hc1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry,Nat.add_zero]
  have hp0 : DecimalDigits.carry q L =
      (q 0 + DecimalDigits.carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  have hg : DecimalDigits.carry q L = 1 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · have hsmall : q 0 < 10 := by omega
      have hl1 : DecimalDigits.carry q 1 = 0 := by
        rw [hc1]
        exact Nat.div_eq_of_lt hsmall
      have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
      simp only [h0,hc0,hl1,hz,Nat.sub_zero,Nat.reduceAdd,
        Nat.add_zero,Nat.zero_add,Nat.mul_zero] at he
      omega
    · omega
  have he0 := next_column_overflow_outer q L ha.1 hg
  rw [h0,hc1] at he0
  have hv0 : q 0 = 10 := by omega
  have hl1 : DecimalDigits.carry q 1 = 1 := by rw [hc1,hv0]
  have hd1 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1' : extended q L (L - 1) = DecimalDigits.carry q (L - 1) := by
    simp only [Nat.zero_add,Nat.sub_zero,hv0] at hd1
    have hdigit : (10 + DecimalDigits.carry q (L - 1)) % 10 =
        DecimalDigits.carry q (L - 1) := by omega
    exact hd1.trans hdigit
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [h1,hl1,hd1'] at he1
  have hv1 : q 1 = 9 :=
    zero_succ_output_source (q 1) (DecimalDigits.carry q (L - 1)) hq1 he1
  have hhigh1 : DecimalDigits.carry q (L - 1) = 0 := by omega
  have hhigh2 : DecimalDigits.carry q (L - 2) = 0 := by
    have he := hp1
    rw [hhigh1,hv1] at he
    omega
  have hl2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 1
    rw [hv1,hl1]
  have hd2 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hd2' : extended q L (L - 2) = 9 := by
    simpa only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega,
      hv1,hhigh2,Nat.add_zero,Nat.reduceMod] using hd2
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  rw [h2,hl2,hd2'] at he2
  have hsmall2 : q 2 < 10 := by omega
  have hv2 : q 2 = 1 := by omega
  have hl3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = 0
    rw [hv2,hl2]
  have hprefix : wordPrefix q 3 = [10,9,1] := by
    change [q 0,q 1,q 2] = [10,9,1]
    rw [hv0,hv1,hv2]
  have hd3 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  have hd3' : extended q L (L - 3) =
      1 + DecimalDigits.carry q (L - 3) := by
    simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega,hv2] at hd3
    exact hd3.trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨hg,hprefix,hl3,hd3'⟩

/-- The ordinary source is chosen once at the original preceding clock.
The forced shorter width and every successor coefficient are preserved. -/
theorem previous_one_zero_eleven (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,0,11]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e (L - 1)) 3 = [10,9,1] ∧
      DecimalDigits.carry (columnSum e (L - 1)) 3 = 0 ∧
      extended (columnSum e (L - 1)) (L - 1) (L - 1 - 3) =
        1 + DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) ∧
      ∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK3 : 3 ≤ K := by omega
  have ht0 : columnSum d L 0 = 1 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,0,11]
      hp 0 (by decide)
  have ht1 : columnSum d L 1 = 0 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,0,11]
      hp 1 (by decide)
  have ht2 : columnSum d L 2 = 11 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,0,11]
      hp 2 (by decide)
  have hn0 : nextColumns q K 0 = 1 := (hcols 0 (by omega)).trans ht0
  have hn1 : nextColumns q K 1 = 0 := (hcols 1 (by omega)).trans ht1
  have hn2 : nextColumns q K 2 = 11 := (hcols 2 (by omega)).trans ht2
  obtain ⟨hg,hprefix,hl3,hd3⟩ :=
    one_zero_eleven_source_ports q K ha hK3 hn0 hn1 hn2
  have hKL : K = L - 1 := by
    have he := hW
    unfold nextWidth at he
    rw [hg] at he
    simp only [Nat.one_ne_zero,if_false] at he
    omega
  subst K
  exact ⟨e,hprev,hg,hprefix,hl3,hd3,hcols⟩

/-- One genuine earlier ordinary image bounds the fourth coefficient of
the small entrance by11; no late prefix guard is required. -/
theorem actual_one_zero_eleven_fourth_bound (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,0,11]) :
    columnSum d L 3 ≤ 11 := by
  obtain ⟨e,he,hg,hprefix,hl3,hd3,hcols⟩ :=
    previous_one_zero_eleven t L d ht (by omega) hcan hp
  let q := columnSum e (L - 1)
  have ha : Admissible (L - 1) q :=
    NormalizationBridge.canonical_admissible _ _ _ he
  have hb := carry_bounded q (L - 1) ha.2.2.1 (L - 1 - 3) (by omega)
  have hem := folded_emission_overflow q (L - 1) 3 (by omega) hg
  have hm : (q 3 + DecimalDigits.carry q 3) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  change extended q (L - 1) (L - 1 - 3) =
    1 + DecimalDigits.carry q (L - 1 - 3) at hd3
  rw [hd3] at hem
  have hbound : nextColumns q (L - 1) 3 ≤ 11 := by omega
  rw [hcols 3 (by omega)] at hbound
  exact hbound

#print axioms one_zero_eleven_source_ports
#print axioms previous_one_zero_eleven
#print axioms actual_one_zero_eleven_fourth_bound

end Direct196Overflow.AZeroSmallEntrance

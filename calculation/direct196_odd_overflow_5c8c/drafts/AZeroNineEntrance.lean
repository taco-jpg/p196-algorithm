import P196.Direct196Overflow.AZeroSmallEntrance
import P196.Direct196Overflow.AZeroRunCarry

/-! Deeper SAME-history constraints for the remaining A entrance.
The old forward-invariant lookup is reused, not recalculated. -/
namespace Direct196Overflow.AZeroNineEntrance
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem nongrowth_nine_zero_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (L - i) = 0)
    (he : nextColumns q L i = 9) :
    q i = 4 ∧ DecimalDigits.carry q (i + 1) = 0 ∧
      DecimalDigits.carry q (L - 1 - i) = 1 := by
  have hp := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hb := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  have hsmall : q i < 10 := by rw [hh] at hp; omega
  have hc : DecimalDigits.carry q (i + 1) = 0 := by
    change (q i + DecimalDigits.carry q i) / 10 = 0
    rw [hl,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall
  have ho := next_column_no_overflow q L i hi ha.2.2.2.1 hg
  simp only [he,hl,hh,hc,Nat.add_zero,Nat.zero_add,Nat.mul_zero] at ho
  exact ⟨by omega,hc,by omega⟩

private theorem nongrowth_ten_nine_one (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 1) :
    wordPrefix q 3 = [5,4,10] := by
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  obtain ⟨hv0,hl1,hh1⟩ :=
    AZeroRunCarry.nongrowth_even_zero_ports_public q L 0 5 ha
      (by omega) hg hc0 (by simpa only [Nat.sub_zero] using hg) h0
  have hc1 : DecimalDigits.carry q 1 = 0 := by simpa using hl1
  have hcH1 : DecimalDigits.carry q (L - 1) = 0 := by
    simpa only [Nat.sub_zero] using hh1
  obtain ⟨hv1,hl2,hh2⟩ :=
    nongrowth_nine_zero_ports q L 1 ha (by omega) hg hc1 hcH1 h1
  have hc2 : DecimalDigits.carry q 2 = 0 := by simpa using hl2
  have hcH2 : DecimalDigits.carry q (L - 2) = 1 := by
    simpa only [show L - 1 - 1 = L - 2 by omega] using hh2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega,hcH2] at hp2
  have hb3 := carry_bounded q L ha.2.2.1 3 (by omega)
  have hbH3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have ho2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  simp only [h2,hc2,hcH2,show L - 1 - 2 = L - 3 by omega,
    Nat.reduceAdd,Nat.add_zero,Nat.zero_add] at ho2
  have hv2 : q 2 = 10 := by omega
  change [q 0,q 1,q 2] = [5,4,10]
  rw [hv0,hv1,hv2]

private theorem overflow_ten_nine_one (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 1) :
    wordPrefix q 3 = [9,9,11] ∧ DecimalDigits.carry q 3 = 1 ∧
      extended q L (L - 3) = 1 + DecimalDigits.carry q (L - 3) := by
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hc1eq : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry,Nat.add_zero]
  have he0 := next_column_overflow_outer q L ha.1 hg
  rw [h0,hc1eq] at he0
  have hv0 : q 0 = 9 := by omega
  have hc1 : DecimalDigits.carry q 1 = 0 := by rw [hc1eq,hv0]
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hg,hv0] at hp0
  have hh1 : DecimalDigits.carry q (L - 1) = 1 := by omega
  have hd1 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1' : extended q L (L - 1) = 0 := by
    simpa only [Nat.zero_add,Nat.sub_zero,hv0,hh1,
      Nat.reduceAdd,Nat.reduceMod] using hd1
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  simp only [h1,hc1,hd1',Nat.add_zero] at he1
  have hv1 : q 1 = 9 := by omega
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 0
    rw [hv1,hc1]
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega,hv1,hh1] at hp1
  have hh2 : DecimalDigits.carry q (L - 2) = 1 := by omega
  have hd2 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hd2' : extended q L (L - 2) = 0 := by
    simpa only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega,
      hv1,hh2,Nat.reduceMod] using hd2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega,hh2] at hp2
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  simp only [h2,hc2,hd2',Nat.add_zero] at he2
  have hv2 : q 2 = 11 := by omega
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = 1
    rw [hv2,hc2]
  have hd3 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  have hd3' : extended q L (L - 3) =
      1 + DecimalDigits.carry q (L - 3) := by
    simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega,hv2] at hd3
    have he : (11 + DecimalDigits.carry q (L - 3)) % 10 =
        1 + DecimalDigits.carry q (L - 3) := by omega
    exact hd3.trans he
  have hp : wordPrefix q 3 = [9,9,11] := by
    change [q 0,q 1,q 2] = [9,9,11]
    rw [hv0,hv1,hv2]
  exact ⟨hp,hc3,hd3'⟩

/-- Both alternatives use the SAME complete source and carry stream. -/
theorem ten_nine_one_source_options (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 1) :
    (DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [5,4,10]) ∨
    (DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [9,9,11] ∧
      DecimalDigits.carry q 3 = 1 ∧
      extended q L (L - 3) = 1 + DecimalDigits.carry q (L - 3)) := by
  by_cases hg : DecimalDigits.carry q L = 0
  · exact Or.inl ⟨hg,nongrowth_ten_nine_one q L ha hL hg h0 h1 h2⟩
  · have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hg1 : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨hp,hl,hd⟩ := overflow_ten_nine_one q L ha hL hg1 h0 h1 h2
    exact Or.inr ⟨hg1,hp,hl,hd⟩

/-- The exact predecessor clock is at least100. The old invariant removes
only5410 and retains the actual shorter9911 row with its complete output. -/
theorem late_previous_ten_nine_one (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,9,1]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e (L - 1)) 3 = [9,9,11] ∧
      DecimalDigits.carry (columnSum e (L - 1)) 3 = 1 ∧
      extended (columnSum e (L - 1)) (L - 1) (L - 1 - 3) =
        1 + DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) ∧
      ∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK3 : 3 ≤ K := by omega
  have ht0 : columnSum d L 0 = 10 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 0 (by decide)
  have ht1 : columnSum d L 1 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 1 (by decide)
  have ht2 : columnSum d L 2 = 1 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 2 (by decide)
  have hn0 : nextColumns q K 0 = 10 := (hcols 0 (by omega)).trans ht0
  have hn1 : nextColumns q K 1 = 9 := (hcols 1 (by omega)).trans ht1
  have hn2 : nextColumns q K 2 = 1 := (hcols 2 (by omega)).trans ht2
  have hgood : DecimalDigits.carry q K = 1 ∧ wordPrefix q 3 = [9,9,11] ∧
      DecimalDigits.carry q 3 = 1 ∧
      extended q K (K - 3) = 1 + DecimalDigits.carry q (K - 3) := by
    rcases ten_nine_one_source_options q K ha hK3 hn0 hn1 hn2 with hbad | hgood
    · have hguard := (ForwardPrefix.late_prefix_mem (t - 1) K e hprev (by omega)).2
      unfold Agent124.Forward.Mem at hguard
      rw [hbad.2,AZeroOuterHistory.saved_prefix_lookups.2.2.2.2.2.2.1] at hguard
      exact False.elim (Bool.false_ne_true hguard)
    · exact hgood
  obtain ⟨hg,hprefix,hl3,hd3⟩ := hgood
  have hKL : K = L - 1 := by
    have he := hW
    unfold nextWidth at he
    rw [hg] at he
    simp only [Nat.one_ne_zero,if_false] at he
    omega
  subst K
  exact ⟨e,hprev,hg,hprefix,hl3,hd3,hcols⟩

/-- The lower bound excludes a zero fourth coefficient. Both bounds use
the same delayed digit of the actual9911 predecessor. -/
theorem late_ten_nine_one_fourth_range (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,9,1]) :
    1 ≤ columnSum d L 3 ∧ columnSum d L 3 ≤ 11 := by
  obtain ⟨e,he,hg,hprefix,hl3,hd3,hcols⟩ :=
    late_previous_ten_nine_one t L d ht (by omega) hcan hp
  let q := columnSum e (L - 1)
  have ha : Admissible (L - 1) q := NormalizationBridge.canonical_admissible _ _ _ he
  have hb := carry_bounded q (L - 1) ha.2.2.1 (L - 1 - 3) (by omega)
  have hem := folded_emission_overflow q (L - 1) 3 (by omega) hg
  have hm : (q 3 + DecimalDigits.carry q 3) % 10 < 10 := Nat.mod_lt _ (by decide)
  change extended q (L - 1) (L - 1 - 3) =
    1 + DecimalDigits.carry q (L - 1 - 3) at hd3
  rw [hd3] at hem
  have hbound : 1 ≤ nextColumns q (L - 1) 3 ∧
      nextColumns q (L - 1) 3 ≤ 11 := by constructor <;> omega
  rw [hcols 3 (by omega)] at hbound
  exact hbound

#print axioms ten_nine_one_source_options
#print axioms late_previous_ten_nine_one
#print axioms late_ten_nine_one_fourth_range
end Direct196Overflow.AZeroNineEntrance

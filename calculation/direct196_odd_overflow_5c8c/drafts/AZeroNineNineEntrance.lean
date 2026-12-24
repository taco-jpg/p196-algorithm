import P196.Direct196Overflow.AZeroNineEntrance

/-! Earlier SAME-row restrictions at the remaining A entrance.
The 9911 inverse retains both distinct reflected carry cases.
The fourth-source restriction keeps the actual 1091 output coefficient.
These are necessary conditions, not an avoidance theorem. -/
namespace Direct196Overflow.AZeroNineNineEntrance
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem unit_residue_source_cases (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hp : b = (a + c) / 10)
    (he : (a + 1) % 10 + b = 1) :
    (a = 0 ∧ b = 0) ∨ (a = 9 ∧ b = 1 ∧ c = 1) := by
  have hdivide := Nat.mod_add_div (a + 1) 10
  have hdiv : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with hzero | hone
  · left
    refine ⟨?_,hzero⟩
    rcases hdiv with hlow | hhigh <;> omega
  · right
    have ha9 : a = 9 := by
      rcases hdiv with hlow | hhigh <;> omega
    refine ⟨ha9,hone,?_⟩
    rw [ha9,hone] at hp
    omega

private theorem ten_residue_source_case (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hp : b = (a + c) / 10)
    (he : (a + 1) % 10 + b = 10) :
    a = 18 ∧ b = 1 := by
  have hm : (a + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hone : b = 1 := by omega
  have hdivide := Nat.mod_add_div (a + 1) 10
  have hdiv : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  refine ⟨?_,hone⟩
  rcases hdiv with hlow | hhigh <;> omega

private theorem overflow_nine_nine_third_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (h0 : nextColumns q L 0 = 9)
    (h1 : nextColumns q L 1 = 9) :
    nextColumns q L 2 ≤ 10 := by
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hc1eq : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry,Nat.add_zero]
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hg] at hp0
  have he0 := next_column_overflow_outer q L ha.1 hg
  rw [h0,hc1eq] at he0
  have hv0 : q 0 = 18 := by omega
  have hl1 : DecimalDigits.carry q 1 = 1 := by rw [hc1eq,hv0]
  have hd1 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1' : extended q L (L - 1) =
      8 + DecimalDigits.carry q (L - 1) := by
    simp only [Nat.zero_add,Nat.sub_zero,hv0] at hd1
    have he : (18 + DecimalDigits.carry q (L - 1)) % 10 =
        8 + DecimalDigits.carry q (L - 1) := by omega
    exact hd1.trans he
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [h1,hl1,hd1'] at he1
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  have hcases :
      (q 1 = 0 ∧ DecimalDigits.carry q (L - 1) = 0) ∨
      (q 1 = 9 ∧ DecimalDigits.carry q (L - 1) = 1 ∧
        DecimalDigits.carry q (L - 2) = 1) := by
    apply unit_residue_source_cases (q 1) (DecimalDigits.carry q (L - 1))
      (DecimalDigits.carry q (L - 2)) hq1 hb1 hb2 hp1
    omega
  have hd2 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hd2' : extended q L (L - 2) =
      (q 1 + DecimalDigits.carry q (L - 2)) % 10 := by
    simpa only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] using hd2
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  rw [hd2'] at he2
  have hm : (q 2 + DecimalDigits.carry q 2) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  rcases hcases with ⟨hz,_⟩ | ⟨hn,_,hh⟩
  · rw [hz,Nat.zero_add] at he2
    have hmod : DecimalDigits.carry q (L - 2) % 10 =
        DecimalDigits.carry q (L - 2) := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at he2
    omega
  · rw [hn,hh] at he2
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he2
    omega

/-- Both alternatives retain the SAME source and its actual ports. -/
theorem nine_nine_eleven_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 9)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 11) :
    DecimalDigits.carry q L = 0 ∧ DecimalDigits.carry q 3 = 1 ∧
      ((wordPrefix q 3 = [4,9,15] ∧
          DecimalDigits.carry q (L - 3) = 1) ∨
       (wordPrefix q 3 = [4,14,15] ∧
          DecimalDigits.carry q (L - 3) = 0)) := by
  have hbL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · exact hz
    · have hg1 : DecimalDigits.carry q L = 1 := by omega
      have hb := overflow_nine_nine_third_bound q L ha hL hg1 h0 h1
      omega
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hc2bound := carry_bounded q L ha.2.2.1 2 (by omega)
  have hc3bound := carry_bounded q L ha.2.2.1 3 (by omega)
  have hc3eq : DecimalDigits.carry q 3 =
      (q 2 + DecimalDigits.carry q 2) / 10 := rfl
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hg] at hp0
  have hsmall0 : q 0 < 10 := by omega
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    simpa only [Nat.add_zero] using Nat.div_eq_of_lt hsmall0
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [h0,hc0,hc1,hg,Nat.sub_zero,Nat.reduceAdd,
    Nat.add_zero,Nat.zero_add,Nat.mul_zero] at he0
  have hv0 : q 0 = 4 := by omega
  have hh1 : DecimalDigits.carry q (L - 1) = 1 := by omega
  have hc2eq : DecimalDigits.carry q 2 = q 1 / 10 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = q 1 / 10
    rw [hc1,Nat.add_zero]
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega,hh1] at hp1
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  simp only [h1,hc1,hh1,show L - 1 - 1 = L - 2 by omega,
    Nat.reduceAdd,Nat.add_zero,Nat.zero_add] at he1
  have hcases :
      (q 1 = 9 ∧ DecimalDigits.carry q 2 = 0 ∧
          DecimalDigits.carry q (L - 2) = 1) ∨
      (q 1 = 14 ∧ DecimalDigits.carry q 2 = 1 ∧
          DecimalDigits.carry q (L - 2) = 1) := by omega
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  simp only [h2,show L - 1 - 2 = L - 3 by omega,Nat.reduceAdd] at he2
  rcases hcases with ⟨hv1,hl2,hh2⟩ | ⟨hv1,hl2,hh2⟩
  · rw [hh2] at hp2
    rw [hl2,hh2] at he2
    have hv2 : q 2 = 15 := by omega
    have hh3 : DecimalDigits.carry q (L - 3) = 1 := by omega
    have hl3 : DecimalDigits.carry q 3 = 1 := by
      change (q 2 + DecimalDigits.carry q 2) / 10 = 1
      rw [hv2,hl2]
    have hp : wordPrefix q 3 = [4,9,15] := by
      change [q 0,q 1,q 2] = [4,9,15]
      rw [hv0,hv1,hv2]
    exact ⟨hg,hl3,Or.inl ⟨hp,hh3⟩⟩
  · rw [hh2] at hp2
    rw [hl2,hh2] at he2
    have hv2 : q 2 = 15 := by omega
    have hh3 : DecimalDigits.carry q (L - 3) = 0 := by omega
    have hl3 : DecimalDigits.carry q 3 = 1 := by
      change (q 2 + DecimalDigits.carry q 2) / 10 = 1
      rw [hv2,hl2]
    have hp : wordPrefix q 3 = [4,14,15] := by
      change [q 0,q 1,q 2] = [4,14,15]
      rw [hv0,hv1,hv2]
    exact ⟨hg,hl3,Or.inr ⟨hp,hh3⟩⟩

/-- Select the actual predecessor once, retaining its unchanged physical
width and every nextColumns identity with the correlated ports. -/
theorem previous_nine_nine_eleven (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,11]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum e L) 3 = 1 ∧
      ((wordPrefix (columnSum e L) 3 = [4,9,15] ∧
          DecimalDigits.carry (columnSum e L) (L - 3) = 1) ∨
       (wordPrefix (columnSum e L) 3 = [4,14,15] ∧
          DecimalDigits.carry (columnSum e L) (L - 3) = 0)) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have ht0 : columnSum d L 0 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [9,9,11] hp 0 (by decide)
  have ht1 : columnSum d L 1 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [9,9,11] hp 1 (by decide)
  have ht2 : columnSum d L 2 = 11 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [9,9,11] hp 2 (by decide)
  obtain ⟨hg,hl3,hcases⟩ := nine_nine_eleven_source_ports q K ha (by omega)
    ((hcols 0 (by omega)).trans ht0)
    ((hcols 1 (by omega)).trans ht1)
    ((hcols 2 (by omega)).trans ht2)
  have hKL : K = L := by simpa only [nextWidth,hg,if_pos rfl] using hW
  subst K
  exact ⟨e,hprev,hg,hl3,hcases,hcols⟩

/-- Use the same outgoing fourth coefficient and reflected carry.
In particular, output11 forces source18, not a freely chosen port. -/
theorem ten_nine_one_fourth_source_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 1)
    (hfourth : nextColumns q L 3 = 2 ∨ nextColumns q L 3 = 11) :
    (nextColumns q L 3 = 2 ∧
      ((q 3 = 0 ∧ DecimalDigits.carry q (L - 3) = 0) ∨
       (q 3 = 9 ∧ DecimalDigits.carry q (L - 3) = 1))) ∨
    (nextColumns q L 3 = 11 ∧ q 3 = 18 ∧
      DecimalDigits.carry q (L - 3) = 1) := by
  have hsource := AZeroNineEntrance.ten_nine_one_source_options q L ha
    (by omega) h0 h1 h2
  have hports : DecimalDigits.carry q 3 = 1 ∧
      extended q L (L - 3) = 1 + DecimalDigits.carry q (L - 3) := by
    rcases hsource with hbad | hgood
    · omega
    · exact hgood.2.2
  have hq3 := ha.2.2.1 3 (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hh4 := carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  have hp3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 3 = L - 4 by omega] at hp3
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  rw [hports.1,hports.2] at he3
  rcases hfourth with htwo | heleven
  · have hunit : (q 3 + 1) % 10 + DecimalDigits.carry q (L - 3) = 1 := by
      omega
    have hcases := unit_residue_source_cases (q 3)
      (DecimalDigits.carry q (L - 3)) (DecimalDigits.carry q (L - 4))
      hq3 hh3 hh4 hp3 hunit
    rcases hcases with hzero | ⟨hn,hh,_⟩
    · exact Or.inl ⟨htwo,Or.inl hzero⟩
    · exact Or.inl ⟨htwo,Or.inr ⟨hn,hh⟩⟩
  · have hten : (q 3 + 1) % 10 + DecimalDigits.carry q (L - 3) = 10 := by
      omega
    obtain ⟨hv,hh⟩ := ten_residue_source_case (q 3)
      (DecimalDigits.carry q (L - 3)) (DecimalDigits.carry q (L - 4))
      hq3 hh3 hh4 hp3 hten
    exact Or.inr ⟨heleven,hv,hh⟩

/-- The deeper source remains attached to the original actual clock,
whole output, and the actual fourth value. -/
theorem late_ten_nine_one_fourth_sources (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,9,1])
    (hfourth : columnSum d L 3 = 2 ∨ columnSum d L 3 = 11) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e (L - 1)) 3 = [9,9,11] ∧
      ((columnSum d L 3 = 2 ∧
          ((columnSum e (L - 1) 3 = 0 ∧
              DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) = 0) ∨
           (columnSum e (L - 1) 3 = 9 ∧
              DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) = 1))) ∨
       (columnSum d L 3 = 11 ∧ columnSum e (L - 1) 3 = 18 ∧
          DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) = 1)) ∧
      ∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i := by
  obtain ⟨e,he,hg,hprefix,_hl3,_hd3,hcols⟩ :=
    AZeroNineEntrance.late_previous_ten_nine_one t L d ht (by omega) hcan hp
  let q := columnSum e (L - 1)
  have ha : Admissible (L - 1) q := NormalizationBridge.canonical_admissible _ _ _ he
  have ht0 : columnSum d L 0 = 10 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 0 (by decide)
  have ht1 : columnSum d L 1 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 1 (by decide)
  have ht2 : columnSum d L 2 = 1 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,9,1] hp 2 (by decide)
  have hstep3 : nextColumns q (L - 1) 3 = columnSum d L 3 :=
    hcols 3 (by omega)
  have hfourth' : nextColumns q (L - 1) 3 = 2 ∨
      nextColumns q (L - 1) 3 = 11 := by
    rw [hstep3]
    exact hfourth
  have hc := ten_nine_one_fourth_source_cases q (L - 1) ha (by omega) hg
    ((hcols 0 (by omega)).trans ht0)
    ((hcols 1 (by omega)).trans ht1)
    ((hcols 2 (by omega)).trans ht2) hfourth'
  rw [hstep3] at hc
  exact ⟨e,he,hg,hprefix,hc,hcols⟩

#print axioms nine_nine_eleven_source_ports
#print axioms previous_nine_nine_eleven
#print axioms ten_nine_one_fourth_source_cases
#print axioms late_ten_nine_one_fourth_sources
end Direct196Overflow.AZeroNineNineEntrance

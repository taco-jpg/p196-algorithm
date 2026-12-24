import P196.Direct196Overflow.AZeroNineEntrance

/-!
The SAME initial neutral hold retains correlated fourth-column alternatives.
A second hold9 has two inverse branches; it is not silently replaced by14.
The existing late1091 entrance removes only the branch whose actual earlier
fourth coefficient is0. No new inverse census or forward closure is used.
-/
namespace Direct196Overflow.AZeroHoldFourth

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem first_scalar (a b y : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hh : (a + b) / 10 = 1)
    (hy : y = 9 ∨ y = 14)
    (he : y + 10 * (a / 10 + 1) = 2 * a + b) :
    (y = 9 ∧ a = 9 ∧ b = 1) ∨
    (y = 9 ∧ a = 14 ∧ b = 1) ∨
    (y = 14 ∧ a = 17 ∧ b = 0) := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hy with hy | hy
  · rw [hy] at he
    rcases hd with hzero | hone
    · rw [hzero] at he
      left
      omega
    · rw [hone] at he
      right
      left
      omega
  · rw [hy] at he
    right
    right
    rcases hd with hzero | hone
    · rw [hzero] at he
      omega
    · rw [hone] at he
      omega

private theorem third_scalar (a b y : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hh : (a + b) / 10 = 0)
    (hy : y = 4 ∨ y = 7 ∨ y = 8)
    (he : y + 10 * ((a + 1) / 10) = 2 * a + 1 + b) :
    (y = 4 ∧ a = 1 ∧ b = 1) ∨
    (y = 7 ∧ a = 3 ∧ b = 0) ∨
    (y = 8 ∧ a = 3 ∧ b = 1) := by
  have hsmall : a < 10 := by omega
  have hd : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    rcases hy with h4 | h7 | h8
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  · rw [hone] at he
    omega

private theorem overflow_scalar (a b y : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hy : y = 1 ∨ y = 3)
    (he : y = a % 10 + 1 + (a + b) / 10) :
    (y = 1 ∧ a = 0) ∨ (y = 3 ∧ (a = 2 ∨ a = 11)) := by
  by_cases hsmall : a < 10
  · rw [Nat.mod_eq_of_lt hsmall] at he
    rcases hy with h1 | h3
    · exact Or.inl ⟨h1,by omega⟩
    · have ha2 : a ≤ 2 := by omega
      have hquot : (a + b) / 10 = 0 := by omega
      rw [hquot] at he
      exact Or.inr ⟨h3,Or.inl (by omega)⟩
  · have hquotA : a / 10 = 1 := by omega
    have hquotB : (a + b) / 10 = 1 := by omega
    have hdecomp := Nat.mod_add_div a 10
    rw [hquotA] at hdecomp
    rw [hquotB] at he
    rcases hy with h1 | h3
    · omega
    · exact Or.inr ⟨h3,Or.inr (by omega)⟩

/-- The existing1011 entrance exposes the fourth predecessor coefficient,
with the quotient on the SAME source's reflected carry port. -/
theorem one_zero_eleven_fourth_preimage_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 0)
    (h2 : nextColumns q L 2 = 11)
    (h3 : nextColumns q L 3 = 1 ∨ nextColumns q L 3 = 3) :
    (nextColumns q L 3 = 1 ∧ q 3 = 0) ∨
    (nextColumns q L 3 = 3 ∧ (q 3 = 2 ∨ q 3 = 11)) := by
  obtain ⟨hg,_,hl3,hd3⟩ :=
    AZeroSmallEntrance.one_zero_eleven_source_ports q L ha (by omega) h0 h1 h2
  have hp3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 3 = L - 4 by omega] at hp3
  have he := folded_emission_overflow q L 3 (by omega) hg
  rw [hl3,hd3,Nat.add_zero,hp3] at he
  have hem : nextColumns q L 3 =
      q 3 % 10 + 1 + (q 3 + DecimalDigits.carry q (L - 4)) / 10 := by
    simpa only [Nat.add_assoc] using he
  exact overflow_scalar (q 3) (DecimalDigits.carry q (L - 4))
    (nextColumns q L 3) (ha.2.2.1 3 (by omega))
    (carry_bounded q L ha.2.2.1 (L - 4) (by omega)) h3 hem

/- The isolated arithmetic and three physical stages below separate proof
elaboration from the ordinary-orbit selector. All public statements and
the default verification limits remain unchanged. -/
private theorem second_scalar (a b y : Nat)
    (hb : b ≤ 1) (hy : y = 9 ∨ y = 14 ∨ y = 17)
    (he : y = 2 * a + b) :
    a = 4 ∨ a = 7 ∨ a = 8 := by
  omega

private theorem three_correlations (y e f g pe pf pg : Nat)
    (he : (y = 9 ∧ e = 9 ∧ pe = 1) ∨
      (y = 9 ∧ e = 14 ∧ pe = 1) ∨
      (y = 14 ∧ e = 17 ∧ pe = 0))
    (hpf : pf ≤ 1) (hmap : e = 2 * f + pf)
    (hg : (f = 4 ∧ g = 1 ∧ pg = 1) ∨
      (f = 7 ∧ g = 3 ∧ pg = 0) ∨
      (f = 8 ∧ g = 3 ∧ pg = 1)) :
    (y = 9 ∧ g = 1 ∧ pg = 1) ∨
      (y = 9 ∧ g = 3 ∧ pg = 0) ∨
      (y = 14 ∧ g = 3 ∧ pg = 1) := by
  omega

private theorem fourth_correlations (y g a pg : Nat)
    (hthree : (y = 9 ∧ g = 1 ∧ pg = 1) ∨
      (y = 9 ∧ g = 3 ∧ pg = 0) ∨
      (y = 14 ∧ g = 3 ∧ pg = 1))
    (ha : (g = 1 ∧ a = 0) ∨ (g = 3 ∧ (a = 2 ∨ a = 11))) :
    (y = 9 ∧ g = 1 ∧ pg = 1 ∧ a = 0) ∨
      (y = 9 ∧ g = 3 ∧ pg = 0 ∧ (a = 2 ∨ a = 11)) ∨
      (y = 14 ∧ g = 3 ∧ pg = 1 ∧ (a = 2 ∨ a = 11)) := by
  omega

private theorem first_hold_step (q r : Nat → Nat) (L : Nat)
    (hL : 5 ≤ L) (ha : Admissible L q)
    (hcq : DecimalDigits.carry q L = 0)
    (hnext : ∀ i, i < L → nextColumns q L i = r i)
    (h0 : r 0 = 8) (h1 : r 1 = 4) (h2 : r 2 = 9)
    (h3 : r 3 = 9 ∨ r 3 = 14) :
    q 0 = 4 ∧ q 1 = 2 ∧ q 2 = 4 ∧
      ((r 3 = 9 ∧ q 3 = 9 ∧ DecimalDigits.carry q (L - 4) = 1) ∨
       (r 3 = 9 ∧ q 3 = 14 ∧ DecimalDigits.carry q (L - 4) = 1) ∨
       (r 3 = 14 ∧ q 3 = 17 ∧ DecimalDigits.carry q (L - 4) = 0)) := by
  obtain ⟨_,he0,he1,hel2,heh2⟩ :=
    AZeroOuterHistory.halving_boundary q L 4 ha (by omega) (Or.inr rfl)
      ((hnext 0 (by omega)).trans h0) ((hnext 1 (by omega)).trans h1)
  obtain ⟨he2,hel3,hem2⟩ :=
    AZeroTripleHistory.third_at_zero_ports q L ha (by omega) hcq hel2 heh2
  rw [hnext 2 (by omega),h2] at he2 hem2
  have he2' : q 2 = 4 := he2
  have heh3 : DecimalDigits.carry q (L - 3) = 1 := by omega
  have hel4 : DecimalDigits.carry q 4 = q 3 / 10 := by
    change (q 3 + DecimalDigits.carry q 3) / 10 = q 3 / 10
    rw [hel3,Nat.add_zero]
  have hep3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have hehigh : (q 3 + DecimalDigits.carry q (L - 4)) / 10 = 1 := by
    rw [show L - 1 - 3 = L - 4 by omega,heh3] at hep3
    exact hep3.symm
  have heemit := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hcq
  have hecol : r 3 + 10 * (q 3 / 10 + 1) =
      2 * q 3 + DecimalDigits.carry q (L - 4) := by
    simpa only [hnext 3 (by omega),Nat.reduceAdd,hel3,hel4,heh3,
      show L - 1 - 3 = L - 4 by omega,Nat.add_zero] using heemit
  have hecases := first_scalar (q 3) (DecimalDigits.carry q (L - 4))
    (r 3) (ha.2.2.1 3 (by omega))
    (carry_bounded q L ha.2.2.1 (L - 4) (by omega)) hehigh h3 hecol
  exact ⟨he0,he1,he2',hecases⟩

private theorem second_hold_step (q r : Nat → Nat) (L : Nat)
    (hL : 5 ≤ L) (ha : Admissible L q)
    (hcq : DecimalDigits.carry q L = 0)
    (hnext : ∀ i, i < L → nextColumns q L i = r i)
    (h0 : r 0 = 4) (h1 : r 1 = 2) (h2 : r 2 = 4)
    (h3 : r 3 = 9 ∨ r 3 = 14 ∨ r 3 = 17) :
    q 0 = 2 ∧ q 1 = 1 ∧ q 2 = 2 ∧
      r 3 = 2 * q 3 + DecimalDigits.carry q (L - 4) ∧
      (q 3 = 4 ∨ q 3 = 7 ∨ q 3 = 8) := by
  obtain ⟨_,hf0,hf1,hfl2,hfh2⟩ :=
    AZeroOuterHistory.halving_boundary q L 2 ha (by omega) (Or.inl rfl)
      ((hnext 0 (by omega)).trans h0) ((hnext 1 (by omega)).trans h1)
  obtain ⟨hf2,hfl3,hfm2⟩ :=
    AZeroTripleHistory.third_at_zero_ports q L ha (by omega) hcq hfl2 hfh2
  rw [hnext 2 (by omega),h2] at hf2 hfm2
  have hf2' : q 2 = 2 := hf2
  have hfh3 : DecimalDigits.carry q (L - 3) = 0 := by omega
  have hfp3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 3 = L - 4 by omega,hfh3] at hfp3
  have hfb := carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  have hfsmall : q 3 < 10 := by omega
  have hfl4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3 + DecimalDigits.carry q 3) / 10 = 0
    rw [hfl3,Nat.add_zero]
    exact Nat.div_eq_of_lt hfsmall
  have hfemit := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hcq
  have hfcol : r 3 = 2 * q 3 + DecimalDigits.carry q (L - 4) := by
    simpa only [hnext 3 (by omega),Nat.reduceAdd,hfl3,hfl4,hfh3,
      show L - 1 - 3 = L - 4 by omega,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero] using hfemit
  have hf3 : q 3 = 4 ∨ q 3 = 7 ∨ q 3 = 8 :=
    second_scalar (q 3) (DecimalDigits.carry q (L - 4)) (r 3) hfb h3 hfcol
  exact ⟨hf0,hf1,hf2',hfcol,hf3⟩

private theorem third_hold_step (q r : Nat → Nat) (L : Nat)
    (hL : 5 ≤ L) (ha : Admissible L q)
    (hcq : DecimalDigits.carry q L = 0)
    (hnext : ∀ i, i < L → nextColumns q L i = r i)
    (h0 : r 0 = 2) (h1 : r 1 = 1) (h2 : r 2 = 2)
    (h3 : r 3 = 4 ∨ r 3 = 7 ∨ r 3 = 8) :
    q 0 = 1 ∧ q 1 = 0 ∧ q 2 = 11 ∧
      ((r 3 = 4 ∧ q 3 = 1 ∧ DecimalDigits.carry q (L - 4) = 1) ∨
       (r 3 = 7 ∧ q 3 = 3 ∧ DecimalDigits.carry q (L - 4) = 0) ∨
       (r 3 = 8 ∧ q 3 = 3 ∧ DecimalDigits.carry q (L - 4) = 1)) := by
  obtain ⟨_,hg0,hg1,hg2,hgl3,_,hgm2⟩ :=
    AZeroTripleHistory.small_triple_source q L ha (by omega)
      ((hnext 0 (by omega)).trans h0) ((hnext 1 (by omega)).trans h1)
      (Or.inl ((hnext 2 (by omega)).trans h2))
  rw [hnext 2 (by omega),h2] at hgm2
  have hgh3 : DecimalDigits.carry q (L - 3) = 0 := by omega
  have hgl4 : DecimalDigits.carry q 4 = (q 3 + 1) / 10 := by
    change (q 3 + DecimalDigits.carry q 3) / 10 = (q 3 + 1) / 10
    rw [hgl3]
  have hgp3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have hghigh : (q 3 + DecimalDigits.carry q (L - 4)) / 10 = 0 := by
    rw [show L - 1 - 3 = L - 4 by omega,hgh3] at hgp3
    exact hgp3.symm
  have hgemit := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hcq
  have hgcol : r 3 + 10 * ((q 3 + 1) / 10) =
      2 * q 3 + 1 + DecimalDigits.carry q (L - 4) := by
    simpa only [hnext 3 (by omega),Nat.reduceAdd,hgl3,hgl4,hgh3,
      show L - 1 - 3 = L - 4 by omega,Nat.add_zero] using hgemit
  have hgcases := third_scalar (q 3) (DecimalDigits.carry q (L - 4))
    (r 3) (ha.2.2.1 3 (by omega))
    (carry_bounded q L ha.2.2.1 (L - 4) (by omega)) hghigh h3 hgcol
  exact ⟨hg0,hg1,hg2,hgcases⟩

/-- Correlated alternatives through four SAME ordinary antecedents.
The two branches with target fourth9 remain distinct, including the
inward carry of the1011 row. -/
theorem previous_initial_hold_fourth (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 14) :
    ∃ g a : Nat → Nat,
      Canonical (orbit 196 (t - 3)) g L ∧
      Canonical (orbit 196 (t - 4)) a (L - 1) ∧
      wordPrefix (columnSum g L) 3 = [1,0,11] ∧
      DecimalDigits.carry (columnSum a (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum a (L - 1)) 3 = [10,9,1] ∧
      DecimalDigits.carry (columnSum a (L - 1)) 3 = 0 ∧
      extended (columnSum a (L - 1)) (L - 1) (L - 1 - 3) =
        1 + DecimalDigits.carry (columnSum a (L - 1)) (L - 1 - 3) ∧
      (∀ i, i < L →
        nextColumns (columnSum a (L - 1)) (L - 1) i = columnSum g L i) ∧
      ((columnSum d L 3 = 9 ∧ columnSum g L 3 = 1 ∧
          DecimalDigits.carry (columnSum g L) (L - 4) = 1 ∧
          columnSum a (L - 1) 3 = 0) ∨
       (columnSum d L 3 = 9 ∧ columnSum g L 3 = 3 ∧
          DecimalDigits.carry (columnSum g L) (L - 4) = 0 ∧
          (columnSum a (L - 1) 3 = 2 ∨ columnSum a (L - 1) 3 = 11)) ∨
       (columnSum d L 3 = 14 ∧ columnSum g L 3 = 3 ∧
          DecimalDigits.carry (columnSum g L) (L - 4) = 1 ∧
          (columnSum a (L - 1) 3 = 2 ∨ columnSum a (L - 1) 3 = 11))) := by
  obtain ⟨e,f,g,he,hf,hg,hge,hgf,hgg,_,_,hpg,hce,hcf,hcg⟩ :=
    AZeroTripleHistory.previous_three_triple_rows t L d (by omega) (by omega)
      hcan h0 h1 (Or.inl h2)
  let qe := columnSum e L
  let qf := columnSum f L
  let qg := columnSum g L
  change DecimalDigits.carry qe L = 0 at hge
  change DecimalDigits.carry qf L = 0 at hgf
  change DecimalDigits.carry qg L = 0 at hgg
  change ∀ i, i < L → nextColumns qe L i = columnSum d L i at hce
  change ∀ i, i < L → nextColumns qf L i = qe i at hcf
  change ∀ i, i < L → nextColumns qg L i = qf i at hcg
  have hae : Admissible L qe := NormalizationBridge.canonical_admissible _ _ _ he
  have haf : Admissible L qf := NormalizationBridge.canonical_admissible _ _ _ hf
  have hag : Admissible L qg := NormalizationBridge.canonical_admissible _ _ _ hg
  obtain ⟨he0,he1,he2',hecases⟩ :=
    first_hold_step qe (columnSum d L) L hL hae hge hce h0 h1 h2 h3
  have he3 : qe 3 = 9 ∨ qe 3 = 14 ∨ qe 3 = 17 := by
    rcases hecases with hecase | hecase | hecase
    · exact Or.inl hecase.2.1
    · exact Or.inr (Or.inl hecase.2.1)
    · exact Or.inr (Or.inr hecase.2.1)
  obtain ⟨hf0,hf1,hf2',hfcol,hf3⟩ :=
    second_hold_step qf qe L hL haf hgf hcf he0 he1 he2' he3
  obtain ⟨hg0,hg1,hg2,hgcases⟩ :=
    third_hold_step qg qf L hL hag hgg hcg hf0 hf1 hf2' hf3
  have hcombined := three_correlations (columnSum d L 3) (qe 3) (qf 3) (qg 3)
    (DecimalDigits.carry qe (L - 4)) (DecimalDigits.carry qf (L - 4))
    (DecimalDigits.carry qg (L - 4)) hecases
    (carry_bounded qf L haf.2.2.1 (L - 4) (by omega)) hfcol hgcases
  have hg3 : qg 3 = 1 ∨ qg 3 = 3 := by
    rcases hgcases with hgcase | hgcase | hgcase
    · exact Or.inl hgcase.2.1
    · exact Or.inr hgcase.2.1
    · exact Or.inr hgcase.2.1
  obtain ⟨a,ha,hga,hpa,hal3,had3,hca⟩ :=
    AZeroSmallEntrance.previous_one_zero_eleven (t - 3) L g
      (by omega) (by omega) hg hpg
  have ha' : Canonical (orbit 196 (t - 4)) a (L - 1) := by
    simpa only [show t - 3 - 1 = t - 4 by omega] using ha
  let qa := columnSum a (L - 1)
  have haa : Admissible (L - 1) qa :=
    NormalizationBridge.canonical_admissible _ _ _ ha'
  have han0 : nextColumns qa (L - 1) 0 = 1 :=
    (hca 0 (by omega)).trans hg0
  have han1 : nextColumns qa (L - 1) 1 = 0 :=
    (hca 1 (by omega)).trans hg1
  have han2 : nextColumns qa (L - 1) 2 = 11 :=
    (hca 2 (by omega)).trans hg2
  have han3 : nextColumns qa (L - 1) 3 = 1 ∨
      nextColumns qa (L - 1) 3 = 3 := by
    rw [hca 3 (by omega)]
    exact hg3
  have hacases := one_zero_eleven_fourth_preimage_cases qa (L - 1)
    haa (by omega) han0 han1 han2 han3
  rw [hca 3 (by omega)] at hacases
  change (qg 3 = 1 ∧ qa 3 = 0) ∨
    (qg 3 = 3 ∧ (qa 3 = 2 ∨ qa 3 = 11)) at hacases
  refine ⟨g,a,hg,ha',hpg,hga,hpa,hal3,had3,hca,?_⟩
  change (columnSum d L 3 = 9 ∧ qg 3 = 1 ∧
      DecimalDigits.carry qg (L - 4) = 1 ∧ qa 3 = 0) ∨
    (columnSum d L 3 = 9 ∧ qg 3 = 3 ∧
      DecimalDigits.carry qg (L - 4) = 0 ∧ (qa 3 = 2 ∨ qa 3 = 11)) ∨
    (columnSum d L 3 = 14 ∧ qg 3 = 3 ∧
      DecimalDigits.carry qg (L - 4) = 1 ∧ (qa 3 = 2 ∨ qa 3 = 11))
  exact fourth_correlations (columnSum d L 3) (qg 3) (qa 3)
    (DecimalDigits.carry qg (L - 4)) hcombined hacases

/-- The late1091 theorem eliminates only the zero fourth subcase.
The alternative second hold9 survives with a different actual inward port.
The clock105 here belongs to the original84 row, not a later first hit. -/
theorem late_initial_hold_fourth (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 14) :
    ∃ g a : Nat → Nat,
      Canonical (orbit 196 (t - 3)) g L ∧
      Canonical (orbit 196 (t - 4)) a (L - 1) ∧
      wordPrefix (columnSum g L) 3 = [1,0,11] ∧
      DecimalDigits.carry (columnSum a (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum a (L - 1)) 3 = [10,9,1] ∧
      DecimalDigits.carry (columnSum a (L - 1)) 3 = 0 ∧
      extended (columnSum a (L - 1)) (L - 1) (L - 1 - 3) =
        1 + DecimalDigits.carry (columnSum a (L - 1)) (L - 1 - 3) ∧
      (∀ i, i < L →
        nextColumns (columnSum a (L - 1)) (L - 1) i = columnSum g L i) ∧
      columnSum g L 3 = 3 ∧
      (columnSum a (L - 1) 3 = 2 ∨ columnSum a (L - 1) 3 = 11) ∧
      ((columnSum d L 3 = 9 ∧
          DecimalDigits.carry (columnSum g L) (L - 4) = 0) ∨
       (columnSum d L 3 = 14 ∧
          DecimalDigits.carry (columnSum g L) (L - 4) = 1)) := by
  obtain ⟨g,a,hg,ha,hpg,hga,hpa,hal3,had3,hca,hcases⟩ :=
    previous_initial_hold_fourth t L d (by omega) (by omega) hcan h0 h1 h2 h3
  have hbound := AZeroNineEntrance.late_ten_nine_one_fourth_range
    (t - 4) (L - 1) a (by omega) (by omega) ha hpa
  refine ⟨g,a,hg,ha,hpg,hga,hpa,hal3,had3,hca,?_⟩
  rcases hcases with hzero | hhold | hmove
  · omega
  · exact ⟨hhold.2.1,hhold.2.2.2,Or.inl ⟨hhold.1,hhold.2.2.1⟩⟩
  · exact ⟨hmove.2.1,hmove.2.2.2,Or.inr ⟨hmove.1,hmove.2.2.1⟩⟩

#print axioms one_zero_eleven_fourth_preimage_cases
#print axioms previous_initial_hold_fourth
#print axioms late_initial_hold_fourth
end Direct196Overflow.AZeroHoldFourth

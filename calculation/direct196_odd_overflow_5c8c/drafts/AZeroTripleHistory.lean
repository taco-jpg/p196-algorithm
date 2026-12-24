import P196.Direct196Overflow.AZeroOuterHistory

/-!
The same remaining A entrance retains its third column through three
earlier nongrowth rows. The two physical zero ports halve the coefficient;
the next small image excludes overflow and forces source1,0,11.
Every ordinary row below is selected from the same original orbit.
-/
namespace Direct196Overflow.AZeroTripleHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

/-- A first neutral letter at the already established entrance state1
uses the existing Route constructors, without a new inverse grammar. -/
theorem neutral_first_coefficient (q : Nat → Nat) (n finish : Nat)
    (hr : Route 1 (interval q 2 (n + 1)) finish) :
    q 2 = 9 ∨ q 2 = 14 := by
  have hhead : ∀ (a : Nat) (w : List Nat) (s : Nat),
      Route 1 (a :: w) s → a = 9 ∨ a = 14 := by
    intro a w s h
    cases h with
    | hold _ _ => exact Or.inl rfl
    | move _ => exact Or.inr rfl
  exact hhead (q 2) (interval q 3 n) finish hr

/-- The actual zero ports before column2 force its low carry to remain
zero and divide its emitted coefficient by2. -/
theorem third_at_zero_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q 2 = 0)
    (hh : DecimalDigits.carry q (L - 2) = 0) :
    q 2 = nextColumns q L 2 / 2 ∧
      DecimalDigits.carry q 3 = 0 ∧
      nextColumns q L 2 =
        2 * q 2 + DecimalDigits.carry q (L - 3) := by
  have hp := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega,hh] at hp
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hsmall : q 2 < 10 := by omega
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = 0
    rw [hl,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall
  have he := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  rw [show L - 1 - 2 = L - 3 by omega] at he
  have hem : nextColumns q L 2 =
      2 * q 2 + DecimalDigits.carry q (L - 3) := by
    simpa only [Nat.reduceAdd,hl,hh,hc3,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero] using he
  exact ⟨by omega,hc3,hem⟩

private theorem small_third_scalar (a b y : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1)
    (hh : (a + b) / 10 = 1)
    (hy : y = 2 ∨ y = 3)
    (he : y + 10 * (a / 10 + 1) = 2 * a + b) :
    a = 11 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

/-- A physical image2,1,2 or2,1,3 cannot overflow. Its SAME source is
1,0,11, including the actual inward carry on each side. -/
theorem small_triple_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 1)
    (h2 : nextColumns q L 2 = 2 ∨ nextColumns q L 2 = 3) :
    DecimalDigits.carry q L = 0 ∧
      q 0 = 1 ∧ q 1 = 0 ∧ q 2 = 11 ∧
      DecimalDigits.carry q 3 = 1 ∧
      DecimalDigits.carry q (L - 2) = 1 ∧
      nextColumns q L 2 = 2 + DecimalDigits.carry q (L - 3) := by
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hbL := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hh1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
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
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · exact hz
    · have hone : DecimalDigits.carry q L = 1 := by omega
      have he0 := next_column_overflow_outer q L ha.1 hone
      rw [h0,hc1] at he0
      have hv0 : q 0 = 11 := by omega
      have hl1 : DecimalDigits.carry q 1 = 1 := by rw [hc1,hv0]
      have hl2 : DecimalDigits.carry q 2 = (q 1 + 1) / 10 := by
        change (q 1 + DecimalDigits.carry q 1) / 10 = (q 1 + 1) / 10
        rw [hl1]
      have he1 := next_column_overflow_interior q L 1 (by decide)
        (by omega) ha.2.2.2.1 hone
      have hem : 1 + 10 * ((q 1 + 1) / 10 + 1) =
          q 1 + 12 + DecimalDigits.carry q (L - 1) := by
        simpa only [h1,Nat.reduceAdd,Nat.reduceSub,
          show L - 1 + 1 = L by omega,hone,hv0,hl1,hl2,
          Nat.add_assoc] using he1
      have hv1 : q 1 = 9 := by
        have hd : (q 1 + 1) / 10 = 0 ∨ (q 1 + 1) / 10 = 1 := by omega
        rcases hd with hzero | hone'
        · rw [hzero] at hem
          omega
        · rw [hone'] at hem
          omega
      have hhigh1 : DecimalDigits.carry q (L - 1) = 0 := by
        have he := hem
        rw [hv1] at he
        omega
      have hhigh2 : DecimalDigits.carry q (L - 2) = 0 := by
        have he := hp1
        rw [hhigh1,hv1] at he
        omega
      have he2 := folded_emission_overflow q L 2 (by omega) hone
      have hd := folded_delay_update q L 1 (by omega) ha.2.2.2.1
      have hd' : extended q L (L - 2) = 9 := by
        simpa only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega,
          hv1,hhigh2,Nat.add_zero,Nat.reduceMod] using hd
      rw [hd'] at he2
      omega
  have hsmall0 : q 0 < 10 := by omega
  have hl1 : DecimalDigits.carry q 1 = 0 := by
    rw [hc1]
    exact Nat.div_eq_of_lt hsmall0
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [h0,hc0,hl1,hg,Nat.sub_zero,Nat.reduceAdd,
    Nat.add_zero,Nat.zero_add,Nat.mul_zero] at he0
  have hv0 : q 0 = 1 := by omega
  have hhigh1 : DecimalDigits.carry q (L - 1) = 0 := by omega
  have hsmall1 : q 1 < 10 := by omega
  have hl2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 0
    rw [hl1,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall1
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  simp only [h1,hl1,hl2,hhigh1,Nat.reduceAdd,
    show L - 1 - 1 = L - 2 by omega,
    Nat.add_zero,Nat.zero_add,Nat.mul_zero] at he1
  have hv1 : q 1 = 0 := by omega
  have hhigh2 : DecimalDigits.carry q (L - 2) = 1 := by omega
  have hl3 : DecimalDigits.carry q 3 = q 2 / 10 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = q 2 / 10
    rw [hl2,Nat.add_zero]
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hem : nextColumns q L 2 + 10 * (q 2 / 10 + 1) =
      2 * q 2 + DecimalDigits.carry q (L - 3) := by
    simpa only [Nat.reduceAdd,hl2,hl3,hhigh2,
      show L - 1 - 2 = L - 3 by omega,Nat.add_zero] using he2
  have hhigh : (q 2 + DecimalDigits.carry q (L - 3)) / 10 = 1 := by
    rw [hhigh2] at hp2
    exact hp2.symm
  have hv2 := small_third_scalar (q 2)
    (DecimalDigits.carry q (L - 3)) (nextColumns q L 2) hq2 hh3 hhigh h2 hem
  have hl31 : DecimalDigits.carry q 3 = 1 := by rw [hl3,hv2]
  have houtput : nextColumns q L 2 =
      2 + DecimalDigits.carry q (L - 3) := by
    rw [hv2] at hem
    omega
  exact ⟨hg,hv0,hv1,hv2,hl31,hhigh2,houtput⟩

/-- The exact three earlier ordinary rows retain the original canonical
clock, width and every successor coefficient. -/
theorem previous_three_triple_rows (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 9 ∨ columnSum d L 2 = 14) :
    ∃ e f g : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f L ∧
      Canonical (orbit 196 (t - 3)) g L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f L) L = 0 ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      (wordPrefix (columnSum e L) 3 = [4,2,4] ∨
        wordPrefix (columnSum e L) 3 = [4,2,7]) ∧
      (wordPrefix (columnSum f L) 3 = [2,1,2] ∨
        wordPrefix (columnSum f L) 3 = [2,1,3]) ∧
      wordPrefix (columnSum g L) 3 = [1,0,11] ∧
      (∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f L) L i = columnSum e L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum g L) L i = columnSum f L i) := by
  obtain ⟨e,he,hge,he0,he1,hel,heh,hce⟩ :=
    AZeroOuterHistory.previous_halving_pair t L 4 d (by omega) (by omega)
      (Or.inr rfl) hcan h0 h1
  have hae := NormalizationBridge.canonical_admissible _ _ _ he
  have hte := third_at_zero_ports (columnSum e L) L hae (by omega) hge hel heh
  have he2 : columnSum e L 2 = 4 ∨ columnSum e L 2 = 7 := by
    have hcol := hce 2 (by omega)
    rw [hcol] at hte
    rcases h2 with h9 | h14
    · left
      rw [h9] at hte
      exact hte.1
    · right
      rw [h14] at hte
      exact hte.1
  obtain ⟨f,hf,hgf,hf0,hf1,hfl,hfh,hcf⟩ :=
    AZeroOuterHistory.previous_halving_pair (t - 1) L 2 e (by omega)
      (by omega) (Or.inl rfl) he he0 he1
  have hf' : Canonical (orbit 196 (t - 2)) f L := by
    simpa only [show t - 1 - 1 = t - 2 by omega] using hf
  have haf := NormalizationBridge.canonical_admissible _ _ _ hf'
  have htf := third_at_zero_ports (columnSum f L) L haf (by omega) hgf hfl hfh
  have hf2 : columnSum f L 2 = 2 ∨ columnSum f L 2 = 3 := by
    have hcol := hcf 2 (by omega)
    rw [hcol] at htf
    rcases he2 with h4 | h7
    · left
      rw [h4] at htf
      exact htf.1
    · right
      rw [h7] at htf
      exact htf.1
  obtain ⟨g,K,hgprev,hW,hcg⟩ :=
    ZeroGapASecondActual.previous_columns (t - 2) L f (by omega) hf'
  let q := columnSum g K
  change nextWidth q K = L at hW
  have hag : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hgprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK3 : 3 ≤ K := by omega
  have hn0 : nextColumns q K 0 = 2 := (hcg 0 (by omega)).trans hf0
  have hn1 : nextColumns q K 1 = 1 := (hcg 1 (by omega)).trans hf1
  have hn2 : nextColumns q K 2 = 2 ∨ nextColumns q K 2 = 3 := by
    rw [hcg 2 (by omega)]
    exact hf2
  obtain ⟨hgg,hg0,hg1,hg2,_,_,_⟩ := small_triple_source q K hag hK3 hn0 hn1 hn2
  have hKL : K = L := by simpa only [nextWidth,hgg,if_pos rfl] using hW
  subst K
  have hg' : Canonical (orbit 196 (t - 3)) g L := by
    simpa only [show t - 2 - 1 = t - 3 by omega] using hgprev
  have hpe : wordPrefix (columnSum e L) 3 = [4,2,4] ∨
      wordPrefix (columnSum e L) 3 = [4,2,7] := by
    change [columnSum e L 0,columnSum e L 1,columnSum e L 2] = [4,2,4] ∨
      [columnSum e L 0,columnSum e L 1,columnSum e L 2] = [4,2,7]
    rcases he2 with h4 | h7
    · exact Or.inl (by rw [he0,he1,h4])
    · exact Or.inr (by rw [he0,he1,h7])
  have hpf : wordPrefix (columnSum f L) 3 = [2,1,2] ∨
      wordPrefix (columnSum f L) 3 = [2,1,3] := by
    change [columnSum f L 0,columnSum f L 1,columnSum f L 2] = [2,1,2] ∨
      [columnSum f L 0,columnSum f L 1,columnSum f L 2] = [2,1,3]
    rcases hf2 with h2 | h3
    · exact Or.inl (by rw [hf0,hf1,h2])
    · exact Or.inr (by rw [hf0,hf1,h3])
  have hpg : wordPrefix (columnSum g L) 3 = [1,0,11] := by
    change [q 0,q 1,q 2] = [1,0,11]
    rw [hg0,hg1,hg2]
  exact ⟨e,f,g,he,hf',hg',hge,hgf,hgg,hpe,hpf,hpg,hce,hcf,hcg⟩

#print axioms neutral_first_coefficient
#print axioms third_at_zero_ports
#print axioms small_triple_source
#print axioms previous_three_triple_rows

end Direct196Overflow.AZeroTripleHistory

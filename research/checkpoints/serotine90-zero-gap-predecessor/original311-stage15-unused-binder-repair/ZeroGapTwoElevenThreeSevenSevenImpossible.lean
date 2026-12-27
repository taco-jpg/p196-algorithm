import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

/-!
SOURCE_ONLY_NATIVE_PENDING.
The two incoming rows and their complete physical join are supplied unchanged.
The accepted two-incoming clock is invoked directly. The new fifth-cell
contradiction excludes [2,11,3,7,7], including the possible width-five boundary.
No palindrome, new caller age, occurrence, or global exclusion is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem actual_column_bounds
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
      (q i + carry q (L-1-i)) / 10 = carry q (L-i) := by
  refine ⟨hq.2.2.1 i hi, ?_, ?_⟩
  · exact carry_bounded q L hq.2.2.1 (L-1-i) (by omega)
  · exact (folded_carry_transition q L i hi hq.2.2.2.1).2.symm
private theorem actual_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
    (q i + carry q (L-1-i)) / 10 = carry q (L-i) ∧
    (q i + carry q i) % 10 + (q i + carry q (L-1-i)) % 10 =
      nextColumns q L i := by
  obtain ⟨hb, hh, ht⟩ := actual_column_bounds q L i hq hi
  exact ⟨hb, hh, ht, (folded_emission_no_overflow q L i hi
    hq.2.2.2.1 hNG).symm⟩
private theorem growing_successor_emission
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i+1 < L)
    (hG : carry q L = 1) :
    nextColumns q L (i+1) =
      (q (i+1) + carry q (i+1)) % 10 +
        (q i + carry q (L-(i+1))) % 10 := by
  have hd := folded_delay_update q L i (by omega) hq.2.2.2.1
  have hindex : L-1-i = L-(i+1) := by omega
  rw [hindex] at hd
  have he := folded_emission_overflow q L (i+1) hi hG
  rw [hd] at he
  exact he
private theorem nongrowing_zero_one_three
    (x r : Nat) (_hx : x ≤ 18) (hr : r ≤ 1)
    (ht : (x+r)/10 = 1) (he : x%10 + (x+r)%10 = 3) :
    x = 11 ∧ r = 1 := by
  omega


private theorem nongrowing_one_one_seven
    (x r : Nat) (_hx : x ≤ 18) (hr : r ≤ 1)
    (ht : (x+r)/10 = 1) (he : (x+1)%10 + (x+r)%10 = 7) :
    x = 13 ∧ r = 0 := by
  omega

private theorem nongrowing_one_zero_seven
    (x r : Nat) (_hx : x ≤ 18) (hr : r ≤ 1)
    (ht : (x+r)/10 = 0) (he : (x+1)%10 + (x+r)%10 = 7) :
    x = 3 ∧ r = 0 := by
  omega

private theorem growing_third_cell
    (x a b r l : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hr : r ≤ 1)
    (ht : b = (x+r)/10) (hl : l = (x+a)/10)
    (he : (x+a)%10 + (4+9*a+b)%10 = 11) :
    x = 7+9*b ∧ l = b := by
  have hac : a = 0 ∨ a = 1 := by omega
  rcases hac with rfl | rfl <;> omega


private theorem growing_fourth_thirteen
    (x a b r l : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hr : r ≤ 1)
    (ht : b = (x+r)/10) (hl : l = (x+a)/10)
    (he : (x+a)%10 + (7+9*a+b)%10 = 13) :
    x = 6+9*b ∧ l = b := by
  have hac : a = 0 ∨ a = 1 := by omega
  rcases hac with rfl | rfl <;> omega

theorem two_incoming_two_eleven_three_seven_seven_impossible
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 5 ≤ nextWidth q Q)
    (h0 : nextColumns q Q 0 = 2)
    (h1 : nextColumns q Q 1 = 11)
    (h2 : nextColumns q Q 2 = 3)
    (h3 : nextColumns q Q 3 = 7)
    (h4 : nextColumns q Q 4 = 7) : False := by
  have hbase := two_incoming_two_eleven_clock
    v q V Q hv hq hVQ hvq (by omega) h0 h1
  obtain ⟨_hV4, hQ5, hwidth, hvG, hqNG, hq0, _hq1,
    _hql1, hql2, _hqr1, hqr2, _hv0, _hvl1, hvc⟩ := hbase
  obtain ⟨hbq2, hhr3, htr2, heq2⟩ :=
    actual_nongrowing_cell q Q 2 hq (by omega) hqNG
  have hi2 : Q-1-2 = Q-3 := by omega
  simp only [hi2] at hhr3 htr2 heq2
  rw [hqr2] at htr2
  rw [hql2, Nat.add_zero, h2] at heq2
  obtain ⟨hq2, hqr3⟩ := nongrowing_zero_one_three
    (q 2) (carry q (Q-3)) hbq2 hhr3 htr2 heq2
  have hql3 : carry q 3 = 1 := by
    change (q 2 + carry q 2)/10 = 1
    rw [hq2, hql2]
  obtain ⟨hbq3, hhr4, htr3, heq3⟩ :=
    actual_nongrowing_cell q Q 3 hq (by omega) hqNG
  have hi3 : Q-1-3 = Q-4 := by omega
  simp only [hi3] at hhr4 htr3 heq3
  rw [hqr3] at htr3
  rw [hql3, h3] at heq3
  obtain ⟨hq3, hqr4⟩ := nongrowing_one_one_seven
    (q 3) (carry q (Q-4)) hbq3 hhr4 htr3 heq3
  have hql4 : carry q 4 = 1 := by
    change (q 3 + carry q 3)/10 = 1
    rw [hq3, hql3]
  obtain ⟨hbq4, hhr5, htr4, heq4⟩ :=
    actual_nongrowing_cell q Q 4 hq (by omega) hqNG
  have hi4 : Q-1-4 = Q-5 := by omega
  simp only [hi4] at hhr5 htr4 heq4
  rw [hqr4] at htr4
  rw [hql4, h4] at heq4
  obtain ⟨hq4, _hqr5⟩ := nongrowing_one_zero_seven
    (q 4) (carry q (Q-5)) hbq4 hhr5 htr4 heq4
  have hQ6 : 6 ≤ Q := by
    by_cases hfive : Q = 5
    · have hs := hq.2.2.2.1 0 (by omega)
      have hi : Q-1-0 = 4 := by omega
      rw [hi, hq0, hq4] at hs
      omega
    · omega
  have hV5 : 5 ≤ V := by omega
  let a := carry v 2
  let b := carry v (V-2)
  let c := carry v (V-3)
  let h := carry v (V-4)
  have ha : a ≤ 1 := carry_bounded v V hv.2.2.1 2 (by omega)
  have hb : b ≤ 1 := carry_bounded v V hv.2.2.1 (V-2) (Nat.sub_le V 2)
  have hc : c ≤ 1 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
  have hh : h ≤ 1 := carry_bounded v V hv.2.2.1 (V-4) (Nat.sub_le V 4)
  have hv1 : v 1 = 4+9*a := by
    dsimp only [a]
    rcases hvc with ⟨hx, hl, _hr⟩ | ⟨hx, hl, _hr⟩
    · omega
    · omega
  obtain ⟨hbv2, _hrv3, htv2⟩ := actual_column_bounds v V 2 hv (by omega)
  have hvi2 : V-1-2 = V-3 := by omega
  have ht2 : b = (v 2+c)/10 := by
    simpa only [b, c, hvi2] using htv2.symm
  have hl2 : carry v 3 = (v 2+a)/10 := rfl
  have heg2 := growing_successor_emission v V 1 hv (by omega) hvG
  change nextColumns v V 2 =
    (v 2 + carry v 2)%10 + (v 1 + carry v (V-2))%10 at heg2
  have hcol2 : nextColumns v V 2 = 11 := (hvq 2 (by omega)).trans hq2
  rw [hcol2, hv1] at heg2
  obtain ⟨hv2, hvl3⟩ := growing_third_cell
    (v 2) a b c (carry v 3) hbv2 ha hb hc ht2 hl2 heg2.symm
  obtain ⟨hbv3, _hrv4, htv3⟩ := actual_column_bounds v V 3 hv (by omega)
  have hvi3 : V-1-3 = V-4 := by omega
  have ht3 : c = (v 3+h)/10 := by
    simpa only [c, h, hvi3] using htv3.symm
  have hl3 : carry v 4 = (v 3+b)/10 := by
    change (v 3 + carry v 3)/10 = (v 3+b)/10
    rw [hvl3]
  have heg3 := growing_successor_emission v V 2 hv (by omega) hvG
  change nextColumns v V 3 =
    (v 3 + carry v 3)%10 + (v 2 + carry v (V-3))%10 at heg3
  have hcol3 : nextColumns v V 3 = 13 := (hvq 3 (by omega)).trans hq3
  rw [hcol3, hv2, hvl3] at heg3
  obtain ⟨hv3, _hvl4⟩ := growing_fourth_thirteen
    (v 3) b c h (carry v 4) hbv3 hb hc hh ht3 hl3 heg3.symm
  have hdelay : 5 ≤ (v 3 + carry v (V-4))%10 := by
    change 5 ≤ (v 3+h)%10
    rw [hv3]
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with hc0 | hc1
    · rw [hc0]
      omega
    · rw [hc1]
      omega
  have heg4 := growing_successor_emission v V 3 hv (by omega) hvG
  change nextColumns v V 4 =
    (v 4 + carry v 4)%10 + (v 3 + carry v (V-4))%10 at heg4
  have hcol4 : nextColumns v V 4 = 3 := (hvq 4 (by omega)).trans hq4
  rw [hcol4] at heg4
  omega

#print axioms two_incoming_two_eleven_three_seven_seven_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible

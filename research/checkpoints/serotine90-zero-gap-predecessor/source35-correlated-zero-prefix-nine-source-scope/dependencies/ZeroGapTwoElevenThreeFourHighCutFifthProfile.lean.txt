import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
This refinement keeps the supplied v, q and t and both complete column joins.
The explicit target high carry forces the fifth columns q4=14 and v4=9.
The accepted clock and existing four-column profile are used directly.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile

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
private theorem nongrowing_high_cut_next_cell
    (x r y s : Nat) (hx : x ≤ 18) (hr : r ≤ 1) (hs : s ≤ 1)
    (hxt : (x+r)/10 = 1)
    (hxy : (x+1)%10 + (x+r)%10 = y)
    (hyt : (y+s)/10 = 1) : 14 ≤ x := by
  omega

private theorem growing_high_cut_fifth_cell
    (x c h r : Nat) (hx : x ≤ 18)
    (hc : c ≤ 1) (hh : h ≤ 1) (hr : r ≤ 1)
    (ht : (x+r)/10 = h)
    (he : 14 ≤ (x+c)%10 + (4+9*c+h)%10) :
    c = 0 ∧ h = 1 ∧ x = 9 ∧ r = 1 ∧
      (x+c)/10 = 0 ∧ (x+c)%10 + (4+9*c+h)%10 = 14 := by
  have hcb : c = 0 ∨ c = 1 := by omega
  have hhb : h = 0 ∨ h = 1 := by omega
  have hrb : r = 0 ∨ r = 1 := by omega
  rcases hcb with rfl | rfl <;>
    rcases hhb with rfl | rfl <;>
    rcases hrb with rfl | rfl <;> omega

theorem two_incoming_two_eleven_three_four_high_cut_fifth_profile
    (v q t : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (ht : Admissible (nextWidth q Q) t)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 6 ≤ nextWidth q Q)
    (hqt : ∀ i, i < nextWidth q Q → nextColumns q Q i = t i)
    (h0 : t 0 = 2) (h1 : t 1 = 11)
    (h2 : t 2 = 3) (h3 : t 3 = 4)
    (hhigh : carry t (nextWidth q Q-4) = 1) :
    q 4 = 14 ∧ v 3 = 4 ∧ v 4 = 9 ∧
    carry v 4 = 0 ∧ carry v 5 = 0 ∧
    carry v (V-4) = 1 ∧ carry v (V-5) = 1 ∧
    carry q 5 = 1 ∧
    ∃ e : Nat, e ≤ 1 ∧ carry q (Q-5) = e ∧
      t 4 = 9+e ∧ carry t 5 = e := by
  have hW4 : 4 ≤ nextWidth q Q := by omega
  obtain ⟨hclock, hq2, hq3, hql3, hql4, hqr3, hqr4,
    a, b, c, h, ha, hb, hc, hh, hvp, hvl, hvr⟩ :=
    two_incoming_two_eleven_three_four_profile
      v q V Q hv hq hVQ hvq hW4
      ((hqt 0 (by omega)).trans h0)
      ((hqt 1 (by omega)).trans h1)
      ((hqt 2 (by omega)).trans h2)
      ((hqt 3 (by omega)).trans h3)
  obtain ⟨hV4, hQ5, hVQwidth, hvG, hqNG, hq0, hq1,
    hql1, hql2, hqr1, hqr2, hv0, hvl1, hvc⟩ := hclock
  have hwidth : nextWidth q Q = Q := by
    simp only [nextWidth, if_pos hqNG]
  have hQ6 : 6 ≤ Q := by simpa only [hwidth] using hW
  have hV5 : 5 ≤ V := by omega
  have htQ : Admissible Q t := by simpa only [hwidth] using ht
  have hqtQ : ∀ i, i < Q → nextColumns q Q i = t i := by
    simpa only [hwidth] using hqt
  have hhighQ : carry t (Q-4) = 1 := by
    simpa only [hwidth] using hhigh
  obtain ⟨hbt4, hrt5, htt4⟩ := actual_column_bounds t Q 4 htQ (by omega)
  rw [hhighQ] at htt4
  obtain ⟨hbq4, hrq5, htq4, heq4⟩ :=
    actual_nongrowing_cell q Q 4 hq (by omega) hqNG
  rw [hqr4] at htq4
  rw [hql4, hqtQ 4 (by omega)] at heq4
  have hq14 : 14 ≤ q 4 :=
    nongrowing_high_cut_next_cell
      (q 4) (carry q (Q-1-4)) (t 4) (carry t (Q-1-4))
      hbq4 hrq5 hrt5 htq4 heq4 htt4
  have hv3 : v 3 = 4+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hvp
  have hvl4 : carry v 4 = c :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hvl
  have hvr4 : carry v (V-4) = h :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hvr
  obtain ⟨hbv4, hrv5, htv4⟩ := actual_column_bounds v V 4 hv (by omega)
  have hvi4 : V-1-4 = V-5 := by omega
  rw [hvi4, hvr4] at htv4
  rw [hvi4] at hrv5
  have heg4 := growing_successor_emission v V 3 hv (by omega) hvG
  change nextColumns v V 4 =
    (v 4 + carry v 4)%10 + (v 3 + carry v (V-4))%10 at heg4
  rw [hvq 4 (by omega), hvl4, hv3, hvr4] at heg4
  have hsum14 : 14 ≤ (v 4+c)%10 + (4+9*c+h)%10 := by
    rw [← heg4]
    exact hq14
  obtain ⟨hc0, hh1, hv4, hrv51, hvdiv0, hsum⟩ :=
    growing_high_cut_fifth_cell
      (v 4) c h (carry v (V-5)) hbv4 hc hh hrv5 htv4 hsum14
  have hq4 : q 4 = 14 := heg4.trans hsum
  have hv34 : v 3 = 4 := by rw [hv3, hc0]
  have hvl40 : carry v 4 = 0 := hvl4.trans hc0
  have hvl50 : carry v 5 = 0 := by
    change (v 4 + carry v 4)/10 = 0
    rw [hvl4]
    exact hvdiv0
  have hvr41 : carry v (V-4) = 1 := hvr4.trans hh1
  have hql5 : carry q 5 = 1 := by
    change (q 4 + carry q 4)/10 = 1
    rw [hq4, hql4]
  let e := carry q (Q-5)
  have he : e ≤ 1 := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)
  have hqi4 : Q-1-4 = Q-5 := by omega
  have ht4 : t 4 = 9+e := by
    rw [hq4, hqi4] at heq4
    change (14+1)%10 + (14+e)%10 = t 4 at heq4
    omega
  have htl1 : carry t 1 = 0 := by
    change (t 0 + 0)/10 = 0
    rw [h0]
  have htl2 : carry t 2 = 1 := by
    change (t 1 + carry t 1)/10 = 1
    rw [h1, htl1]
  have htl3 : carry t 3 = 0 := by
    change (t 2 + carry t 2)/10 = 0
    rw [h2, htl2]
  have htl4 : carry t 4 = 0 := by
    change (t 3 + carry t 3)/10 = 0
    rw [h3, htl3]
  have htl5 : carry t 5 = e := by
    change (t 4 + carry t 4)/10 = e
    rw [ht4, htl4]
    omega
  exact ⟨hq4, hv34, hv4, hvl40, hvl50, hvr41, hrv51, hql5,
    e, he, rfl, ht4, htl5⟩

#print axioms two_incoming_two_eleven_three_four_high_cut_fifth_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile

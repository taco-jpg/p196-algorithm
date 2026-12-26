import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

The SAME admissible incoming row for a genuine successor with prefix
10/4/(5 or14)/(5 or14) has four correlated nongrowing profiles or five
correlated growing profiles. The growing source-width3 case is excluded
internally from its actual carry cuts; the caller assumes only target width4.

The nongrowing10/4/5/5 arm is retained: source5/2/2/12 with low0001 and
reflected0011 is consistent, as the separate specified-value record
10039224 ->52332225 confirms. No occurrence on the actual196 orbit,
independent realizability of every branch, or global exclusion is claimed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourFiveFourteenIncomingProfiles

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem folded_step
    (a : Nat → Nat) (K j lo hi T : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hj : j<K)
    (hlo : carry a j=lo) (hhi : carry a (K-j)=hi)
    (ht : nextColumns a K j=T) :
    a j≤18 ∧ carry a (j+1)≤1 ∧ carry a (K-(j+1))≤1 ∧
    carry a (j+1)=(a j+lo)/10 ∧
    hi=(a j+carry a (K-(j+1)))/10 ∧
    T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have hlow : carry a (j+1)=(a j+lo)/10 := by
    change (a j+carry a j)/10=(a j+lo)/10
    rw [hlo]
  have hback := (folded_carry_transition a K j hj hs).2
  have hback' : hi=(a j+carry a (K-(j+1)))/10 := by
    simpa only [hhi,show K-1-j=K-(j+1) by omega] using hback
  have he := next_column_no_overflow a K j hj hs hc
  have he' : T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
    simpa only [ht,hlo,hhi,show K-1-j=K-(j+1) by omega] using he
  exact ⟨ha.2.2.1 j hj,hb (j+1) (by omega),
    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩

private theorem overflow_head
    (a : Nat → Nat) (K q : Nat) (ha : Admissible K a)
    (hc : carry a K=1) (hq : nextColumns a K 0=q) :
    a 0≤18 ∧ carry a 1=a 0/10 ∧ q+10*carry a 1=a 0+1 ∧
      carry a (K-1)≤1 ∧ 1=(a 0+carry a (K-1))/10 := by
  have hlow : carry a 1=a 0/10 := by simp only [carry,Nat.add_zero]
  have hlabel := next_column_overflow_outer a K ha.1 hc
  rw [hq] at hlabel
  have hhigh := carry_bounded a K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hfolded := (folded_carry_transition a K 0 ha.1 ha.2.2.2.1).2
  have hback : 1=(a 0+carry a (K-1))/10 := by
    simpa only [Nat.sub_zero,hc] using hfolded
  exact ⟨ha.2.2.1 0 ha.1,hlow,hlabel,hhigh,hback⟩

private theorem growing_step
    (q : Nat → Nat) (L i lo hi out : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (hi0 : 0 < i) (hiL : i < L)
    (hlow : carry q i = lo) (hhigh : carry q (L-i) = hi)
    (htarget : nextColumns q L i = out) :
    q i ≤ 18 ∧ carry q (i+1) ≤ 1 ∧ carry q (L-(i+1)) ≤ 1 ∧
    carry q (i+1) = (q i + lo) / 10 ∧
    hi = (q i + carry q (L-(i+1))) / 10 ∧
    out + 10 * (carry q (i+1) + carry q (L-i+1)) =
      q i + q (i-1) + lo + hi := by
  have hb := carry_bounded q L hq.2.2.1
  have hloweq : carry q (i+1) = (q i + lo) / 10 := by
    change (q i + carry q i) / 10 = (q i + lo) / 10
    rw [hlow]
  have hback := (folded_carry_transition q L i hiL hq.2.2.2.1).2
  have hbackeq : hi = (q i + carry q (L-(i+1))) / 10 := by
    simpa only [hhigh, show L-1-i = L-(i+1) by omega] using hback
  have he := next_column_overflow_interior q L i hi0 hiL hq.2.2.2.1 hG
  have heq :
      out + 10 * (carry q (i+1) + carry q (L-i+1)) =
        q i + q (i-1) + lo + hi := by
    simpa only [htarget, hlow, hhigh] using he
  exact ⟨hq.2.2.1 i hiL, hb (i+1) (by omega),
    hb (L-(i+1)) (Nat.sub_le _ _), hloweq, hbackeq, heq⟩

def NongrowingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 2 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
  ((nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 2 ∧ q 3 = 12 ∧ carry q 4 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 1) ∨
   (nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 2 ∧ q 3 = 17 ∧ carry q 4 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 0) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 7 ∧ q 3 = 2 ∧ carry q 4 = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = 1) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 7 ∧ q 3 = 7 ∧ carry q 4 = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = 0))

def GrowingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 1 ∧ q 0 = 9 ∧ q 1 = 14 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1 ∧
  carry q (L-4) ≤ 1 ∧
  ((nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 0 ∧ q 3 = 5 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
      carry q (L-2) = 0 ∧ carry q (L-3) = 0) ∨
   (nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 0 ∧ q 3 = 14 ∧ carry q 3 = 0 ∧ carry q 4 = 1 ∧
      carry q (L-2) = 0 ∧ carry q (L-3) = 1) ∨
   (nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 9 ∧ q 3 = 14 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
      carry q (L-2) = 1 ∧ carry q (L-3) = 1) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 18 ∧ q 3 = 5 ∧ carry q 3 = 1 ∧ carry q 4 = 0 ∧
      carry q (L-2) = 1 ∧ carry q (L-3) = 0) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 18 ∧ q 3 = 14 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
      carry q (L-2) = 1 ∧ carry q (L-3) = 1))

def TenFourFiveFourteenIncomingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ L ∧ (NongrowingProfile q L ∨ GrowingProfile q L)

private theorem nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hNG : carry q L = 0) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 4)
    (h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14) :
    4 ≤ L ∧ NongrowingProfile q L := by
  have hL : 4 ≤ L := by
    simpa only [nextWidth, hNG, if_true] using hW
  have hh0 : carry q (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hNG
  obtain ⟨b0, l1, h1b, e1, t0, f0⟩ :=
    folded_step q L 0 0 0 10 hq hNG (by omega) rfl hh0 h0
  change carry q 1 ≤ 1 at l1
  change carry q (L-1) ≤ 1 at h1b
  change carry q 1 = q 0 / 10 at e1
  change 0 = (q 0 + carry q (L-1)) / 10 at t0
  change 10 + 10 * carry q 1 = 2 * q 0 + carry q (L-1) at f0
  have hFirst : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 0 := by
    omega
  obtain ⟨hq0, hl1, hh1⟩ := hFirst
  obtain ⟨b1, l2, h2b, e2, t1, f1⟩ :=
    folded_step q L 1 0 0 4 hq hNG (by omega) hl1 hh1 h1
  change carry q 2 ≤ 1 at l2
  change carry q (L-2) ≤ 1 at h2b
  change carry q 2 = q 1 / 10 at e2
  change 0 = (q 1 + carry q (L-2)) / 10 at t1
  change 4 + 10 * carry q 2 = 2 * q 1 + carry q (L-2) at f1
  have hSecond : q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 := by
    omega
  obtain ⟨hq1, hl2, hh2⟩ := hSecond
  obtain ⟨b2, l3, h3b, e3, t2, f2⟩ :=
    folded_step q L 2 0 0 (nextColumns q L 2)
      hq hNG (by omega) hl2 hh2 rfl
  change carry q 3 ≤ 1 at l3
  change carry q (L-3) ≤ 1 at h3b
  change carry q 3 = q 2 / 10 at e3
  change 0 = (q 2 + carry q (L-3)) / 10 at t2
  change nextColumns q L 2 + 10 * carry q 3 =
    2 * q 2 + carry q (L-3) at f2
  have hThird :
      (nextColumns q L 2 = 5 ∧ q 2 = 2 ∧
        carry q 3 = 0 ∧ carry q (L-3) = 1) ∨
      (nextColumns q L 2 = 14 ∧ q 2 = 7 ∧
        carry q 3 = 0 ∧ carry q (L-3) = 0) := by
    rcases h2 with hFive | hFourteen
    · exact Or.inl ⟨hFive, by omega, by omega, by omega⟩
    · exact Or.inr ⟨hFourteen, by omega, by omega, by omega⟩
  have hl3 : carry q 3 = 0 := by
    rcases hThird with hFive | hFourteen
    · exact hFive.2.2.1
    · exact hFourteen.2.2.1
  obtain ⟨b3, l4, h4b, e4, t3, f3⟩ :=
    folded_step q L 3 0 (carry q (L-3)) (nextColumns q L 3)
      hq hNG (by omega) hl3 rfl rfl
  change carry q 4 ≤ 1 at l4
  change carry q (L-4) ≤ 1 at h4b
  change carry q 4 = q 3 / 10 at e4
  change carry q (L-3) = (q 3 + carry q (L-4)) / 10 at t3
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L-3)) =
    2 * q 3 + carry q (L-4) at f3
  refine ⟨hL, hNG, hq0, hq1, hl1, hl2, hl3, hh1, hh2, ?_⟩
  rcases hThird with ⟨hFive, hq2, _, hh3⟩ | ⟨hFourteen, hq2, _, hh3⟩
  · rw [hh3] at t3 f3
    rcases h3 with hFive3 | hFourteen3
    · exact Or.inl ⟨hFive, hFive3, hq2, by omega, by omega, hh3, by omega⟩
    · exact Or.inr (Or.inl
        ⟨hFive, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩)
  · rw [hh3] at t3 f3
    rcases h3 with hFive3 | hFourteen3
    · exact Or.inr (Or.inr (Or.inl
        ⟨hFourteen, hFive3, hq2, by omega, by omega, hh3, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hFourteen, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩))

private theorem growing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 4)
    (h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14) :
    4 ≤ L ∧ GrowingProfile q L := by
  have hWg : 4 ≤ L+1 := by
    simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
  have hL3 : 3 ≤ L := by omega
  obtain ⟨b0, e1, f0, h1b, t0⟩ := overflow_head q L 10 hq hG h0
  have hFirst : q 0 = 9 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by
    omega
  obtain ⟨hq0, hl1, hh1⟩ := hFirst
  obtain ⟨b1, l2, h2b, e2, t1, f1⟩ :=
    growing_step q L 1 0 1 4 hq hG (by decide) (by omega) hl1 hh1 h1
  change carry q 2 ≤ 1 at l2
  change carry q (L-2) ≤ 1 at h2b
  change carry q 2 = q 1 / 10 at e2
  change 1 = (q 1 + carry q (L-2)) / 10 at t1
  change 4 + 10 * (carry q 2 + carry q (L-1+1)) =
    q 1 + q 0 + 0 + 1 at f1
  rw [show L-1+1 = L by omega, hG, hq0] at f1
  have hSecond : q 1 = 14 ∧ carry q 2 = 1 := by omega
  obtain ⟨hq1, hl2⟩ := hSecond
  obtain ⟨b2, l3, h3b, e3, t2, f2⟩ :=
    growing_step q L 2 1 (carry q (L-2)) (nextColumns q L 2)
      hq hG (by decide) (by omega) hl2 rfl rfl
  change carry q 3 ≤ 1 at l3
  change carry q (L-3) ≤ 1 at h3b
  change carry q 3 = (q 2 + 1) / 10 at e3
  change carry q (L-2) = (q 2 + carry q (L-3)) / 10 at t2
  change nextColumns q L 2 + 10 * (carry q 3 + carry q (L-2+1)) =
    q 2 + q 1 + 1 + carry q (L-2) at f2
  rw [show L-2+1 = L-1 by omega, hh1, hq1] at f2
  have hThird :
      (nextColumns q L 2 = 5 ∧ q 2 = 0 ∧
        carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
      (nextColumns q L 2 = 5 ∧ q 2 = 9 ∧
        carry q 3 = 1 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 1) ∨
      (nextColumns q L 2 = 14 ∧ q 2 = 18 ∧
        carry q 3 = 1 ∧ carry q (L-2) = 1) := by
    rcases h2 with hFive | hFourteen
    · by_cases hh2 : carry q (L-2) = 0
      · exact Or.inl ⟨hFive, by omega, by omega, hh2⟩
      · have hh2eq : carry q (L-2) = 1 := by omega
        exact Or.inr (Or.inl
          ⟨hFive, by omega, by omega, hh2eq, by omega⟩)
    · exact Or.inr (Or.inr
        ⟨hFourteen, by omega, by omega, by omega⟩)
  have hL4 : 4 ≤ L := by
    by_cases hLarge : 4 ≤ L
    · exact hLarge
    · have hEq : L = 3 := by omega
      rcases hThird with ⟨_, _, hl3, _⟩ |
        ⟨_, _, _, hh2, _⟩ | ⟨_, _, _, hh2⟩
      · have hEnd : carry q 3 = 1 := by simpa only [hEq] using hG
        omega
      · have hLow : carry q 1 = 1 := by
          simpa only [hEq, Nat.reduceSub] using hh2
        omega
      · have hLow : carry q 1 = 1 := by
          simpa only [hEq, Nat.reduceSub] using hh2
        omega
  obtain ⟨b3, l4, h4b, e4, t3, f3⟩ :=
    growing_step q L 3 (carry q 3) (carry q (L-3))
      (nextColumns q L 3) hq hG (by decide) (by omega) rfl rfl rfl
  change carry q 4 ≤ 1 at l4
  change carry q (L-4) ≤ 1 at h4b
  change carry q 4 = (q 3 + carry q 3) / 10 at e4
  change carry q (L-3) = (q 3 + carry q (L-4)) / 10 at t3
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L-3+1)) =
    q 3 + q 2 + carry q 3 + carry q (L-3) at f3
  rw [show L-3+1 = L-2 by omega] at f3
  refine ⟨hL4, hG, hq0, hq1, hl1, hl2, hh1, h4b, ?_⟩
  rcases hThird with ⟨hFive, hq2, hl3, hh2⟩ |
    ⟨hFive, hq2, hl3, hh2, hh3⟩ | ⟨hFourteen, hq2, hl3, hh2⟩
  · rw [hl3] at e4
    rw [hq2, hl3, hh2] at f3
    have hFive3 : nextColumns q L 3 = 5 := by
      rcases h3 with hFive3 | hFourteen3
      · exact hFive3
      · omega
    by_cases hh3 : carry q (L-3) = 0
    · rw [hh3] at t3 f3
      exact Or.inl
        ⟨hFive, hFive3, hq2, by omega, hl3, by omega, hh2, hh3⟩
    · have hh3eq : carry q (L-3) = 1 := by omega
      rw [hh3eq] at t3 f3
      exact Or.inr (Or.inl
        ⟨hFive, hFive3, hq2, by omega, hl3, by omega, hh2, hh3eq⟩)
  · rw [hl3] at e4
    rw [hq2, hl3, hh2, hh3] at f3
    rw [hh3] at t3
    have hFive3 : nextColumns q L 3 = 5 := by
      rcases h3 with hFive3 | hFourteen3
      · exact hFive3
      · omega
    exact Or.inr (Or.inr (Or.inl
      ⟨hFive, hFive3, hq2, by omega, hl3, by omega, hh2, hh3⟩))
  · rw [hl3] at e4
    rw [hq2, hl3, hh2] at f3
    have hFourteen3 : nextColumns q L 3 = 14 := by
      rcases h3 with hFive3 | hFourteen3
      · omega
      · exact hFourteen3
    by_cases hh3 : carry q (L-3) = 0
    · rw [hh3] at t3 f3
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hFourteen, hFourteen3, hq2, by omega, hl3, by omega, hh2, hh3⟩)))
    · have hh3eq : carry q (L-3) = 1 := by omega
      rw [hh3eq] at t3 f3
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hFourteen, hFourteen3, hq2, by omega, hl3, by omega, hh2, hh3eq⟩)))

theorem ten_four_five_fourteen_incoming_profile
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 4)
    (h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14) :
    TenFourFiveFourteenIncomingProfile q L := by
  have hBound := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  by_cases hNG : carry q L = 0
  · obtain ⟨hL, hp⟩ := nongrowing_profile q L hq hNG hW h0 h1 h2 h3
    exact ⟨hL, Or.inl hp⟩
  · have hG : carry q L = 1 := by omega
    obtain ⟨hL, hp⟩ := growing_profile q L hq hG hW h0 h1 h2 h3
    exact ⟨hL, Or.inr hp⟩

#print axioms ten_four_five_fourteen_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourFiveFourteenIncomingProfiles

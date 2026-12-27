import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

The growing outer-ten second-column bound exposes an existing argument:
the two private identity suppliers are copied literally from manager82's
f696889c0ae88ae8a4151f8c43fd56eb51baee97 source. Its growing10/13
contradiction already uses only the first two outputs. The bound below
makes that argument reusable and handles source width1 internally.

The new nongrowing profile refinement keeps the SAME admissible row,
the actual target-width premise, and all four correlated output choices
10/13/(5 or14)/(5 or14), with every low/reflected cut.
No occurrence, independent realizability or global exclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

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

/-- Existing growing outer-ten argument, with no caller width premise. -/
theorem growing_outer_ten_second_le_nine
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (h0 : nextColumns q L 0 = 10) :
    nextColumns q L 1 ≤ 9 := by
  obtain ⟨hb0, hl0, he0, hhr0, ht0⟩ := overflow_head q L 10 hq hG h0
  have hHead : q 0 = 9 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by
    omega
  obtain ⟨hq0, hl1, hh1⟩ := hHead
  have hLpos : 0 < L := hq.1
  have hL2 : 2 ≤ L := by
    by_cases hEq : L = 1
    · have hc1 : carry q 1 = 1 := by simpa only [hEq] using hG
      omega
    · omega
  have hStep := next_column_overflow_interior q L 1
    (by decide) (by omega) hq.2.2.2.1 hG
  have hIndex : L-1+1 = L := by omega
  simp only [Nat.reduceAdd, Nat.reduceSub, hIndex, hG, hq0, hl1, hh1,
    Nat.add_zero] at hStep
  have hLow : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  rw [hl1, Nat.add_zero] at hLow
  have hDiv := Nat.mod_add_div (q 1) 10
  have hMod := Nat.mod_lt (q 1) (by decide : 0 < 10)
  omega

/-- A two-column corollary, still without any caller width assumption. -/
theorem outer_ten_large_second_forces_nongrowth
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (h0 : nextColumns q L 0 = 10) (h1 : 10 ≤ nextColumns q L 1) :
    carry q L = 0 := by
  have hc := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  by_cases hNG : carry q L = 0
  · exact hNG
  · have hG : carry q L = 1 := by omega
    have hSmall := growing_outer_ten_second_le_nine q L hq hG h0
    omega

/-- Each target pair keeps its own source coefficients and carry cuts. -/
def TenThirteenFiveFourteenIncomingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ L ∧ carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 6 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧
  ((nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 12 ∧ q 3 = 12 ∧ carry q 4 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 0) ∨
   (nextColumns q L 2 = 5 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 12 ∧ q 3 = 16 ∧ carry q 4 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 1) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 5 ∧
      q 2 = 17 ∧ q 3 = 2 ∧ carry q 4 = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = 0) ∨
   (nextColumns q L 2 = 14 ∧ nextColumns q L 3 = 14 ∧
      q 2 = 17 ∧ q 3 = 6 ∧ carry q 4 = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = 1))

theorem ten_thirteen_five_fourteen_incoming_profile
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14) :
    TenThirteenFiveFourteenIncomingProfile q L := by
  have hNG : carry q L = 0 :=
    outer_ten_large_second_forces_nongrowth q L hq h0 (by omega)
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
    folded_step q L 1 0 0 13 hq hNG (by omega) hl1 hh1 h1
  change carry q 2 ≤ 1 at l2
  change carry q (L-2) ≤ 1 at h2b
  change carry q 2 = q 1 / 10 at e2
  change 0 = (q 1 + carry q (L-2)) / 10 at t1
  change 13 + 10 * carry q 2 =
    2 * q 1 + carry q (L-2) at f1
  have hSecond : q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 := by
    omega
  obtain ⟨hq1, hl2, hh2⟩ := hSecond
  obtain ⟨b2, l3, h3b, e3, t2, f2⟩ :=
    folded_step q L 2 0 1 (nextColumns q L 2)
      hq hNG (by omega) hl2 hh2 rfl
  change carry q 3 ≤ 1 at l3
  change carry q (L-3) ≤ 1 at h3b
  change carry q 3 = q 2 / 10 at e3
  change 1 = (q 2 + carry q (L-3)) / 10 at t2
  change nextColumns q L 2 + 10 * (carry q 3 + 1) =
    2 * q 2 + carry q (L-3) at f2
  have hThird :
      (nextColumns q L 2 = 5 ∧ q 2 = 12 ∧
        carry q 3 = 1 ∧ carry q (L-3) = 1) ∨
      (nextColumns q L 2 = 14 ∧ q 2 = 17 ∧
        carry q 3 = 1 ∧ carry q (L-3) = 0) := by
    rcases h2 with hFive | hFourteen
    · exact Or.inl ⟨hFive, by omega, by omega, by omega⟩
    · exact Or.inr ⟨hFourteen, by omega, by omega, by omega⟩
  have hl3 : carry q 3 = 1 := by
    rcases hThird with hFive | hFourteen
    · exact hFive.2.2.1
    · exact hFourteen.2.2.1
  obtain ⟨b3, l4, h4b, e4, t3, f3⟩ :=
    folded_step q L 3 1 (carry q (L-3)) (nextColumns q L 3)
      hq hNG (by omega) hl3 rfl rfl
  change carry q 4 ≤ 1 at l4
  change carry q (L-4) ≤ 1 at h4b
  change carry q 4 = (q 3 + 1) / 10 at e4
  change carry q (L-3) = (q 3 + carry q (L-4)) / 10 at t3
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L-3)) =
    2 * q 3 + 1 + carry q (L-4) at f3
  refine ⟨hL, hNG, hq0, hq1, hl1, hl2, hl3, hh1, hh2, ?_⟩
  rcases hThird with ⟨hFive, hq2, _, hh3⟩ | ⟨hFourteen, hq2, _, hh3⟩
  · rcases h3 with hFive3 | hFourteen3
    · exact Or.inl ⟨hFive, hFive3, hq2, by omega, by omega, hh3, by omega⟩
    · exact Or.inr (Or.inl
        ⟨hFive, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩)
  · rcases h3 with hFive3 | hFourteen3
    · exact Or.inr (Or.inr (Or.inl
        ⟨hFourteen, hFive3, hq2, by omega, by omega, hh3, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hFourteen, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩))

#print axioms growing_outer_ten_second_le_nine
#print axioms outer_ten_large_second_forces_nongrowth
#print axioms ten_thirteen_five_fourteen_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

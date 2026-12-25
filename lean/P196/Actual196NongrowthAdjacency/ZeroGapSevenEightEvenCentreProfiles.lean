import P196.Foundations.LychrelDigitSums

/-!
Necessary actual centre profiles for the seven/eight emitted-nine family.
Every row and carry is taken from the same nongrowing e/H/K/M history.
The two K-low implications are explicit strip-derived hypotheses.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The high-H bit remains correlated with all four centre coefficients. -/
def SevenEightEvenCentreProfiles (E H K M delta : Nat) : Prop :=
  (delta = 0 ∧
    ((E = 10 ∧ H = 1 ∧ K = 3 ∧ M = 7) ∨
     (E = 12 ∧ H = 5 ∧ K = 11 ∧ M = 4))) ∨
  (delta = 1 ∧
    ((E = 14 ∧ H = 9 ∧ K = 0 ∧ M = 0) ∨
     (E = 15 ∧ H = 11 ∧ K = 4 ∧ M = 8) ∨
     (E = 17 ∧ H = 15 ∧ K = 12 ∧ M = 5)))

private theorem even_pair_indices (N v : Nat) (hN : N = 2*v+2) :
    v < N ∧ N-1-v = v+1 := by
  constructor <;> omega

private theorem actual_even_pair
    (q : Nat → Nat) (N v a : Nat) (ha : Admissible N q)
    (hc : carry q N = 0) (hN : N = 2*v+2)
    (hlo : carry q v = a) :
    carry q (N-v) = (q v+(q v+a)/10)/10 ∧
      nextColumns q N v =
        (q v+a)%10+(q v+(q v+a)/10)%10 := by
  obtain ⟨hv, hmirror⟩ := even_pair_indices N v hN
  have hnext : carry q (v+1) = (q v+a)/10 := by
    change (q v+carry q v)/10 = (q v+a)/10
    rw [hlo]
  have hhigh := (folded_carry_transition q N v hv ha.2.2.2.1).2
  rw [hmirror, hnext] at hhigh
  have he := folded_emission_no_overflow q N v hv ha.2.2.2.1 hc
  rw [hlo, hmirror, hnext] at he
  exact ⟨hhigh, he⟩

private theorem first_centre_row (E H : Nat)
    (hE : E ≤ 18) (hhigh : (E+E/10)/10 = 1)
    (hrow : H = E%10+(E+E/10)%10) :
    10 ≤ E ∧ H+19 = 2*E := by
  have h10 : 10 ≤ E := by omega
  have hquot : E/10 = 1 := by omega
  rw [hquot] at hrow
  exact ⟨h10, by omega⟩

private theorem centre_row_value (E H : Nat) (hrow : H+19 = 2*E) :
    H = 2*E-19 := by
  omega

private theorem high_zero_source_cases (E H : Nat)
    (hE : E ≤ 18) (h10 : 10 ≤ E) (hrow : H+19 = 2*E)
    (hhigh : (H+(H+1)/10)/10 = 0) :
    E = 10 ∨ E = 11 ∨ E = 12 ∨ E = 13 := by
  omega

private theorem high_one_source_cases (E H : Nat)
    (hE : E ≤ 18) (h10 : 10 ≤ E) (hrow : H+19 = 2*E)
    (hhigh : (H+(H+1)/10)/10 = 1) :
    E = 14 ∨ E = 15 ∨ E = 16 ∨ E = 17 ∨ E = 18 := by
  omega

private theorem bit_one_of_ne_zero (a : Nat) (ha : a ≤ 1) (hne : a ≠ 0) :
    a = 1 := by
  omega


private theorem high_zero_profiles (E H K M : Nat)
    (hE : E ≤ 18) (h10 : 10 ≤ E) (hrow : H+19 = 2*E)
    (hhigh : (H+(H+1)/10)/10 = 0)
    (hK : K = (H+1)%10+(H+(H+1)/10)%10)
    (hM : M = (K+1)%10+(K+(K+1)/10)%10)
    (hsmall : M ≤ 9) :
    (E = 10 ∧ H = 1 ∧ K = 3 ∧ M = 7) ∨
      (E = 12 ∧ H = 5 ∧ K = 11 ∧ M = 4) := by
  have hcases := high_zero_source_cases E H hE h10 hrow hhigh
  have hHform := centre_row_value E H hrow
  rcases hcases with rfl | rfl | rfl | rfl
  all_goals
    simp at hHform
    subst H
    simp at hK
    subst K
    simp at hM
    omega

private theorem high_one_profiles (E H K M : Nat)
    (hE : E ≤ 18) (h10 : 10 ≤ E) (hrow : H+19 = 2*E)
    (hhigh : (H+(H+1)/10)/10 = 1)
    (hK : K = (H+1)%10+(H+(H+1)/10)%10)
    (hM : M = K%10+(K+K/10)%10)
    (hsmall : M ≤ 9) :
    (E = 14 ∧ H = 9 ∧ K = 0 ∧ M = 0) ∨
      (E = 15 ∧ H = 11 ∧ K = 4 ∧ M = 8) ∨
      (E = 17 ∧ H = 15 ∧ K = 12 ∧ M = 5) := by
  have hcases := high_one_source_cases E H hE h10 hrow hhigh
  have hHform := centre_row_value E H hrow
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp at hHform
    subst H
    simp at hK
    subst K
    simp at hM
    omega

/-- Necessary profiles at the actual even centre pair. The three
successors have the same width N, and both K-low implications refer to
that one history. This asserts no realizability of the listed profiles. -/
theorem physical_seven_eight_even_centre_profiles
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hcentre : N = 2*v+2)
    (he0 : carry e v = 0)
    (hh1 : carry (nextColumns e N) v = 1)
    (hehigh : carry e (N-v) = 1)
    (hzero : carry (nextColumns e N) (N-v) = 0 →
      carry (nextColumns (nextColumns e N) N) v = 1)
    (hone : carry (nextColumns e N) (N-v) = 1 →
      carry (nextColumns (nextColumns e N) N) v = 0) :
    SevenEightEvenCentreProfiles
      (e v) (nextColumns e N v)
      (nextColumns (nextColumns e N) N v)
      (nextColumns (nextColumns (nextColumns e N) N) N v)
      (carry (nextColumns e N) (N-v)) := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have hHlow : carry h v = 1 := hh1
  have hkZero : carry h (N-v) = 0 → carry k v = 1 := hzero
  have hkOne : carry h (N-v) = 1 → carry k v = 0 := hone
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  obtain ⟨hv, _⟩ := even_pair_indices N v hcentre
  let E := e v
  let H := h v
  let K := k v
  let M := m v
  let delta := carry h (N-v)
  have hE : E ≤ 18 := ha.2.2.1 v hv
  have hMsmall : M ≤ 9 := hsmall v hv
  have hdelta : delta ≤ 1 :=
    carry_bounded h N haH.2.2.1 (N-v) (Nat.sub_le N v)
  obtain ⟨eHigh, eRow⟩ := actual_even_pair e N v 0 ha hc0 hcentre he0
  change carry e (N-v) = (E+(E+0)/10)/10 at eHigh
  change H = (E+0)%10+(E+(E+0)/10)%10 at eRow
  simp only [Nat.add_zero] at eHigh eRow
  have hEhigh : (E+E/10)/10 = 1 := eHigh.symm.trans hehigh
  obtain ⟨hEten, hlinear⟩ := first_centre_row E H hE hEhigh eRow
  obtain ⟨hHigh, hRow⟩ := actual_even_pair h N v 1 haH hcH hcentre hHlow
  change delta = (H+(H+1)/10)/10 at hHigh
  change K = (H+1)%10+(H+(H+1)/10)%10 at hRow
  change SevenEightEvenCentreProfiles E H K M delta
  dsimp only [SevenEightEvenCentreProfiles]
  by_cases hd : delta = 0
  · have hklow : carry k v = 1 := hkZero hd
    obtain ⟨_, kRow⟩ := actual_even_pair k N v 1 haK hcK hcentre hklow
    change M = (K+1)%10+(K+(K+1)/10)%10 at kRow
    have hhigh0 : (H+(H+1)/10)/10 = 0 := hHigh.symm.trans hd
    exact Or.inl ⟨hd,
      high_zero_profiles E H K M hE hEten hlinear hhigh0 hRow kRow hMsmall⟩
  · have hd1 : delta = 1 := bit_one_of_ne_zero delta hdelta hd
    have hklow : carry k v = 0 := hkOne hd1
    obtain ⟨_, kRow⟩ := actual_even_pair k N v 0 haK hcK hcentre hklow
    change M = (K+0)%10+(K+(K+0)/10)%10 at kRow
    simp only [Nat.add_zero] at kRow
    have hhigh1 : (H+(H+1)/10)/10 = 1 := hHigh.symm.trans hd1
    exact Or.inr ⟨hd1,
      high_one_profiles E H K M hE hEten hlinear hhigh1 hRow kRow hMsmall⟩

#print axioms physical_seven_eight_even_centre_profiles

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles

import P196.DigitCarry.Centres.LowCenters.Recurrence

/-! REPORT_206 §§4–7, including the stated six/five-step and saturated-run
escape bounds on the actual decimal dynamics. -/

namespace PaperLowCenters

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory RunAncestry

theorem width_add_carry (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    nextWidth q L = L + carry q L := by
  have hc := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  unfold nextWidth
  split <;> omega

theorem four_step_nonoverflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ∃ t, t < 4 ∧ carry (iterPairs q L t).2 (iterPairs q L t).1 = 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : ∀ t, t < 4 → carry (iterPairs q L t).2 (iterPairs q L t).1 = 1 := by
    intro t ht
    have ha' := iterPairs_admissible q L t ha
    have hb := carry_bounded (iterPairs q L t).2 (iterPairs q L t).1 ha'.2.2.1
      (iterPairs q L t).1 (Nat.le_refl _)
    have hz : carry (iterPairs q L t).2 (iterPairs q L t).1 ≠ 0 := by
      intro h; exact hn ⟨t,ht,h⟩
    omega
  have hw : ∀ t, t ≤ 4 → (iterPairs q L t).1 = L+t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hcarry := hc t (by omega)
        change nextWidth (iterPairs q L t).2 (iterPairs q L t).1 = L+(t+1)
        rw [width_add_carry _ _ (iterPairs_admissible q L t ha), hcarry, hprev]
        omega
  have hbound := DecimalWidthGrowth.width_upper_bound q L 4 ha
  rw [hw 4 (Nat.le_refl 4)] at hbound
  omega

theorem five_step_overflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ∃ t, t < 5 ∧ carry (iterPairs q L t).2 (iterPairs q L t).1 = 1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : ∀ t, t < 5 → carry (iterPairs q L t).2 (iterPairs q L t).1 = 0 := by
    intro t ht
    have ha' := iterPairs_admissible q L t ha
    have hb := carry_bounded (iterPairs q L t).2 (iterPairs q L t).1 ha'.2.2.1
      (iterPairs q L t).1 (Nat.le_refl _)
    have hz : carry (iterPairs q L t).2 (iterPairs q L t).1 ≠ 1 := by
      intro h; exact hn ⟨t,ht,h⟩
    omega
  have hw : ∀ t, t ≤ 5 → (iterPairs q L t).1 = L := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hcarry := hc t (by omega)
        change nextWidth (iterPairs q L t).2 (iterPairs q L t).1 = L
        rw [width_add_carry _ _ (iterPairs_admissible q L t ha), hcarry, Nat.add_zero, hprev]
  have hbound := DecimalWidthGrowth.width_lower_bound q L 5 ha
  rw [hw 5 (Nat.le_refl 5)] at hbound
  omega

private theorem even_six_schedule (x w g : Nat → Nat)
    (hx : ∀ t, t ≤ 6 → 10 ≤ x t) (htop : x 0 ≤ 17) (heven : w 0 % 2 = 0)
    (hmono : ∀ t, t < 6 → x (t+1) ≤ x t)
    (hd : ∀ t, t < 6 → (w t % 2 = 1 ∧ g t = 1) ∨ x (t+1)+18 ≤ 2*x t)
    (hw : ∀ t, t < 6 → w (t+1) = w t+g t)
    (hg : ∀ t, t < 6 → g t ≤ 1)
    (hno : ¬ (g 0=1 ∧ g 1=1 ∧ g 2=1 ∧ g 3=1)) : False := by
  have x6 := hx 6 (by decide)
  have m0 := hmono 0 (by decide)
  have m1 := hmono 1 (by decide)
  have m2 := hmono 2 (by decide)
  have m3 := hmono 3 (by decide)
  have m4 := hmono 4 (by decide)
  have m5 := hmono 5 (by decide)
  have w0 := hw 0 (by decide)
  have w1 := hw 1 (by decide)
  have w2 := hw 2 (by decide)
  have w3 := hw 3 (by decide)
  have w4 := hw 4 (by decide)
  have g0 := hg 0 (by decide)
  have g1 := hg 1 (by decide)
  have g2 := hg 2 (by decide)
  have g3 := hg 3 (by decide)
  have g4 := hg 4 (by decide)
  rcases hd 0 (by decide) with ⟨s0,o0⟩ | d0 <;>
  rcases hd 1 (by decide) with ⟨s1,o1⟩ | d1 <;>
  rcases hd 2 (by decide) with ⟨s2,o2⟩ | d2 <;>
  rcases hd 3 (by decide) with ⟨s3,o3⟩ | d3 <;>
  rcases hd 4 (by decide) with ⟨s4,o4⟩ | d4 <;>
  rcases hd 5 (by decide) with ⟨s5,o5⟩ | d5 <;>
  simp only [Nat.reduceAdd] at * <;>
  omega

private theorem odd_five_schedule (x w g : Nat → Nat)
    (hx : ∀ t, t ≤ 5 → 10 ≤ x t) (htop : x 0 ≤ 16)
    (hmono : ∀ t, t < 5 → x (t+1) ≤ x t)
    (hd : ∀ t, t < 5 → (w t % 2 = 1 ∧ g t = 1) ∨ x (t+1)+18 ≤ 2*x t)
    (hw : ∀ t, t < 5 → w (t+1) = w t+g t)
    (hg : ∀ t, t < 5 → g t ≤ 1)
    (hno : ¬ (g 0=1 ∧ g 1=1 ∧ g 2=1 ∧ g 3=1)) : False := by
  have x5 := hx 5 (by decide)
  have m0 := hmono 0 (by decide)
  have m1 := hmono 1 (by decide)
  have m2 := hmono 2 (by decide)
  have m3 := hmono 3 (by decide)
  have m4 := hmono 4 (by decide)
  have w0 := hw 0 (by decide)
  have w1 := hw 1 (by decide)
  have w2 := hw 2 (by decide)
  have w3 := hw 3 (by decide)
  have g0 := hg 0 (by decide)
  have g1 := hg 1 (by decide)
  have g2 := hg 2 (by decide)
  have g3 := hg 3 (by decide)
  rcases hd 0 (by decide) with ⟨s0,o0⟩ | d0 <;>
  rcases hd 1 (by decide) with ⟨s1,o1⟩ | d1 <;>
  rcases hd 2 (by decide) with ⟨s2,o2⟩ | d2 <;>
  rcases hd 3 (by decide) with ⟨s3,o3⟩ | d3 <;>
  rcases hd 4 (by decide) with ⟨s4,o4⟩ | d4 <;>
  simp only [Nat.reduceAdd] at * <;>
  omega

private structure HighSchedule (N : Nat) (x w g : Nat → Nat) : Prop where
  mono : ∀ t, t < N → x (t+1) ≤ x t
  phase : ∀ t, t < N → (w t % 2 = 1 ∧ g t = 1) ∨ x (t+1)+18 ≤ 2*x t
  width : ∀ t, t < N → w (t+1) = w t+g t
  carryBound : ∀ t, t < N → g t ≤ 1
  noFour : ¬ (g 0=1 ∧ g 1=1 ∧ g 2=1 ∧ g 3=1)

/-- All hypotheses of the short arithmetic schedule lemma are derived here
from actual iterPairs, including the bound on consecutive overflows. -/
private theorem actual_high_schedule (q : Nat → Nat) (L N : Nat)
    (ha : Admissible L q)
    (hhigh : ∀ t, t ≤ N → 10 ≤ center (iterPairs q L t).2 (iterPairs q L t).1) :
    HighSchedule N
      (fun t => center (iterPairs q L t).2 (iterPairs q L t).1)
      (fun t => (iterPairs q L t).1)
      (fun t => carry (iterPairs q L t).2 (iterPairs q L t).1) := by
  have hb : ∀ t, carry (iterPairs q L t).2 (iterPairs q L t).1 ≤ 1 := by
    intro t
    have hat := iterPairs_admissible q L t ha
    exact carry_bounded _ _ hat.2.2.1 _ (Nat.le_refl _)
  refine ⟨?_, ?_, ?_, fun t _ => hb t, ?_⟩
  · intro t ht
    exact (high_center_step _ _ (iterPairs_admissible q L t ha) (hhigh t (by omega))).1
  · intro t ht
    have h := high_center_step _ _ (iterPairs_admissible q L t ha) (hhigh t (by omega))
    by_cases hd : (iterPairs q L t).1 % 2 = 0 ∨
        carry (iterPairs q L t).2 (iterPairs q L t).1 = 0
    · exact Or.inr (h.2 hd)
    · exact Or.inl ⟨by omega, by have := hb t; omega⟩
  · intro t _
    exact width_add_carry _ _ (iterPairs_admissible q L t ha)
  · intro hall
    obtain ⟨t,ht,hz⟩ := four_step_nonoverflow q L ha
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hall with ⟨h0,h1,h2,h3⟩
    rcases cases with h | h | h | h <;> subst t <;> omega

/-- Odd source width improves the bound from six transitions to five. The
odd-center parity is taken from actual admissibility. -/
theorem low_within_five_odd (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hodd : L % 2 = 1) (htop : center q L < 18) :
    ∃ t, t ≤ 5 ∧ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hx : ∀ t, t ≤ 5 → 10 ≤ center (iterPairs q L t).2 (iterPairs q L t).1 := by
    intro t ht
    have h : ¬ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
      intro h; exact hn ⟨t,ht,h⟩
    omega
  have he : center q L % 2 = 0 := ha.2.2.2.2 _ (center_index L ha.1) (by omega)
  have hs := actual_high_schedule q L 5 ha hx
  exact odd_five_schedule _ _ _ hx (by change center q L ≤ 16; omega)
    hs.mono hs.phase hs.width hs.carryBound hs.noFour

/-- Every center below 18 is low at some time at most six, on the actual
full-word iteration. -/
theorem low_within_six (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (htop : center q L < 18) :
    ∃ t, t ≤ 6 ∧ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  by_cases hodd : L % 2 = 1
  · obtain ⟨t,ht,hx⟩ := low_within_five_odd q L ha hodd htop
    exact ⟨t,by omega,hx⟩
  · classical
    apply Classical.byContradiction
    intro hn
    have hx : ∀ t, t ≤ 6 → 10 ≤ center (iterPairs q L t).2 (iterPairs q L t).1 := by
      intro t ht
      have h : ¬ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
        intro h; exact hn ⟨t,ht,h⟩
      omega
    have hs := actual_high_schedule q L 6 ha hx
    exact even_six_schedule _ _ _ hx (by change center q L ≤ 17; omega)
      (by change L % 2 = 0; omega) hs.mono hs.phase hs.width hs.carryBound hs.noFour

theorem high_center_six_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hhigh : 10 ≤ center q L) (htop : center q L < 18) :
    ∃ t, 0 < t ∧ t ≤ 6 ∧ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  obtain ⟨t,ht,hx⟩ := low_within_six q L ha htop
  have hp : 0 < t := by
    by_cases hz : t=0
    · subst t; change center q L ≤ 9 at hx; omega
    · omega
  exact ⟨t,hp,ht,hx⟩

theorem high_odd_center_five_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hodd : L % 2 = 1)
    (hhigh : 10 ≤ center q L) (htop : center q L < 18) :
    ∃ t, 0 < t ∧ t ≤ 5 ∧ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  obtain ⟨t,ht,hx⟩ := low_within_five_odd q L ha hodd htop
  have hp : 0 < t := by
    by_cases hz : t=0
    · subst t; change center q L ≤ 9 at hx; omega
    · omega
  exact ⟨t,hp,ht,hx⟩

/-- The paper's 5r+6 bound, with r the length of the actual maximal central
18-run. The proof first follows that ancestry, then applies the six-step result. -/
theorem saturated_center_low_bound (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 18 a b) (hs : a+b = L) :
    ∃ t, 0 < t ∧ t ≤ 5*(b-a)+6 ∧
      center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  obtain ⟨s,hs0,hsb,hsx⟩ := center_eighteen_five_run_bound q L a b ha hr hs
  obtain ⟨t,ht,htx⟩ := low_within_six (iterPairs q L s).2 (iterPairs q L s).1
    (iterPairs_admissible q L s ha) hsx
  rw [iterPairs_add] at htx
  exact ⟨s+t,by omega,by omega,htx⟩

/-- Integer-level transfer of the six-step estimate for an arbitrary canonical
positive input. Neither the successor width nor its digits are stipulated. -/
theorem ordinary_six_bound (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hhigh : 10 ≤ center (columnSum d L) L)
    (htop : center (columnSum d L) L < 18) :
    ∃ t, 0 < t ∧ t ≤ 6 ∧ ∃ e K, Canonical (Lychrel196.orbit n t) e K ∧
      center (columnSum e K) K ≤ 9 := by
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  obtain ⟨t,ht0,ht6,hx⟩ := high_center_six_bound (columnSum d L) L ha hhigh htop
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d (columnSum d L) L t hcan
    (fun _ _ => rfl)
  refine ⟨t,ht0,ht6,e,(iterPairs (columnSum d L) L t).1,he,?_⟩
  unfold center at *
  rw [hr _ (center_index _ he.1)]
  exact hx

theorem ordinary_five_bound (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hodd : L % 2 = 1)
    (hhigh : 10 ≤ center (columnSum d L) L) (htop : center (columnSum d L) L < 18) :
    ∃ t, 0 < t ∧ t ≤ 5 ∧ ∃ e K, Canonical (Lychrel196.orbit n t) e K ∧
      center (columnSum e K) K ≤ 9 := by
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  obtain ⟨t,ht0,ht5,hx⟩ := high_odd_center_five_bound (columnSum d L) L ha hodd hhigh htop
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d (columnSum d L) L t hcan
    (fun _ _ => rfl)
  refine ⟨t,ht0,ht5,e,(iterPairs (columnSum d L) L t).1,he,?_⟩
  unfold center at *
  rw [hr _ (center_index _ he.1)]
  exact hx

theorem ordinary_saturated_bound (n : Nat) (d : Nat → Nat) (L a b : Nat)
    (hcan : Canonical n d L) (hr : MaximalRun (columnSum d L) L 18 a b)
    (hs : a+b = L) :
    ∃ t, 0 < t ∧ t ≤ 5*(b-a)+6 ∧ ∃ e K, Canonical (Lychrel196.orbit n t) e K ∧
      center (columnSum e K) K ≤ 9 := by
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  obtain ⟨t,ht0,htb,hx⟩ := saturated_center_low_bound (columnSum d L) L a b ha hr hs
  obtain ⟨e,he,heq⟩ := iterPairs_representation n d (columnSum d L) L t hcan
    (fun _ _ => rfl)
  refine ⟨t,ht0,htb,e,(iterPairs (columnSum d L) L t).1,he,?_⟩
  unfold center at *
  rw [heq _ (center_index _ he.1)]
  exact hx

end PaperLowCenters

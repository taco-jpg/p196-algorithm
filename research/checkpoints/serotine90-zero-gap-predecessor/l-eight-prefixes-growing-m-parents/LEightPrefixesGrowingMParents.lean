import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
This module classifies only GROWING predecessors of the stated eight L words.
The canonical theorem returns an explicit growth implication; it does not claim
nongrowth is impossible or that any listed branch occurs in the original orbit.
The M1=0 branch is essential and is protected by the fixed width10 regression.
The result retains three initial phases and fifteen factorized profiles.
For L4=14 the following reflected carry remains free within its bit bound.
The public raw 4489 theorem supplies the stronger fifth-column upper bound11.
Only canonical Foundation equations are used; no inverse/rank/finite certificate.
-/

namespace P196.Direct196Nongrowth.LEightPrefixesGrowingMParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem scalar_bit_cases (b : Nat) (hb : b ≤ 1) :
    b = 0 ∨ b = 1 := by omega

private theorem scalar_growing_four_outer (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 4 + 10 * c = x + 1) :
    x = 13 ∧ c = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_four_after_thirteen (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + z) / 10)
    (_he : 4 + 10 * (c + 1) = x + 13 + 1 + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨
      (x = 9 ∧ c = 1 ∧ b = 1 ∧ z = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;>
    rcases scalar_bit_cases z hz with rfl | rfl <;> omega

private theorem scalar_eight_after_zero_nine (x c b z p : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hp : p ≤ 1)
    (_hc : c = (x + p) / 10) (_hr : b = (x + z) / 10)
    (_he : 8 + 10 * (c + p) = x + 9 * p + p + b) :
    (x = 8 ∧ c = 0 ∧ b = 0) ∨
      (x = 17 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_nine_after_eight_seventeen (x c b z r : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hrBit : r ≤ 1)
    (_hc : c = (x + r) / 10) (_hr : b = (x + z) / 10)
    (_he : 9 + 10 * (c + r) = x + (8 + 9 * r) + r + b) :
    (x = 1 ∧ c = 0 ∧ b = 0) ∨
      (x = 10 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases r hrBit with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fourteen_after_eight_seventeen (x c b z r : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hrBit : r ≤ 1)
    (_hc : c = (x + r) / 10) (_hr : b = (x + z) / 10)
    (_he : 14 + 10 * (c + r) = x + (8 + 9 * r) + r + b) :
    (x = 6 ∧ c = 0 ∧ b = 0) ∨
      (x = 15 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases r hrBit with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_after_one_ten_le_eleven (u x c b s : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hs : s ≤ 1)
    (_hc : c = (x + s) / 10)
    (_he : u + 10 * (c + s) = x + (1 + 9 * s) + s + b) :
    u ≤ 11 := by
  rcases scalar_bit_cases s hs with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_high_not_le_eleven (u : Nat)
    (hu : u = 15 ∨ u = 17 ∨ u = 16 ∨ u = 18)
    (h : u ≤ 11) : False := by
  rcases hu with rfl | rfl | rfl | rfl <;> omega

private theorem scalar_fourteen_after_six_fifteen (x c b z s : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hs : s ≤ 1)
    (_hc : c = (x + s) / 10) (_hr : b = (x + z) / 10)
    (_he : 14 + 10 * (c + s) = x + (6 + 9 * s) + s + b) :
    (x = 8 ∧ c = 0 ∧ b = 0) ∨
      (x = 17 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases s hs with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_sixteen_after_six_fifteen (x c b z s : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hz : z ≤ 1) (hs : s ≤ 1)
    (_hc : c = (x + s) / 10) (_hr : b = (x + z) / 10)
    (_he : 16 + 10 * (c + s) = x + (6 + 9 * s) + s + b) :
    x = 9 ∧ c = 0 ∧ b = 1 ∧ z = 1 ∧ s = 0 := by
  rcases scalar_bit_cases s hs with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;>
    rcases scalar_bit_cases z hz with rfl | rfl <;> omega

private theorem scalar_high_after_six_fifteen (u x c b s : Nat)
    (hu : u = 17 ∨ u = 18)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hs : s ≤ 1)
    (_hc : c = (x + s) / 10)
    (_he : u + 10 * (c + s) = x + (6 + 9 * s) + s + b) : False := by
  rcases hu with rfl | rfl <;>
    rcases scalar_bit_cases s hs with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_width_six (K : Nat) (hK : 5 ≤ K) (hne : K ≠ 5) :
    6 ≤ K := by omega

private theorem regression_index_cases (i : Nat) (hi : i < 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega

private theorem regression_no_center (i : Nat) (h : i = 10 - 1 - i) :
    False := by omega

private theorem growing_four_four_eight_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 3 ≤ N)
    (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) :
    q 0 = 13 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 8 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 17 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 17 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      q 2 = 8 + 9 * carry q 3 ∧ backCarry q N 2 = carry q 3 := by
  have hIndex (a : Nat) (ha : a < 3) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hLowBit (a : Nat) (ha : a ≤ 3) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hEq0
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_four_outer
    (q 0) (carry q 1) (backCarry q N 1)
    (hq.2.2.1 0 (hIndex 0 (by decide)))
    (hLowBit 1 (by decide)) (hBit 1) hDiv0 hStep0 hEq0
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hPhase1 := scalar_four_after_thirteen
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hq.2.2.1 1 (hIndex 1 (by decide)))
    (hLowBit 2 (by decide)) (hBit 1) (hBit 2) hDiv1 hStep1 hEq1
  have hForm1 : q 1 = 9 * carry q 2 ∧ backCarry q N 1 = carry q 2 := by
    rcases hPhase1 with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,_hBack2⟩
    · exact ⟨by simp only [hQ1,hLow2,Nat.mul_zero,Nat.mul_one],
        hBack1.trans hLow2.symm⟩
    · exact ⟨by simp only [hQ1,hLow2,Nat.mul_zero,Nat.mul_one],
        hBack1.trans hLow2.symm⟩
  have hDiv2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).1
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  have hEq2 := growing_balance q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
  rw [h2,hForm1.1,hForm1.2] at hEq2
  have hPhase2 := scalar_eight_after_zero_nine
    (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (hq.2.2.1 2 (hIndex 2 (by decide)))
    (hLowBit 3 (by decide)) (hBit 2) (hBit 3) (hLowBit 2 (by decide))
    hDiv2 hStep2 hEq2
  have hForm2 : q 2 = 8 + 9 * carry q 3 ∧ backCarry q N 2 = carry q 3 := by
    rcases hPhase2 with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
    · exact ⟨by simp only [hQ2,hLow3,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack2.trans hLow3.symm⟩
    · exact ⟨by simp only [hQ2,hLow3,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack2.trans hLow3.symm⟩
  have hInitial : ((q 1 = 0 ∧ q 2 = 8 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 17 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 17 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) := by
    rcases hPhase1 with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2High⟩
    · rcases hPhase2 with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
      · exact Or.inl ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩
      · exact Or.inr (Or.inl ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩)
    · rcases hPhase2 with ⟨_hQ2,_hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
      · exact False.elim (Nat.one_ne_zero (hBack2High.symm.trans hBack2))
      · exact Or.inr (Or.inr ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩)
  exact ⟨hQ0,hLow1,hInitial,hForm2.1,hForm2.2⟩

theorem growing_l_4489_fifth_le_eleven
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧ nextColumns q N 3 = 9) :
    nextColumns q N 4 ≤ 11 := by
  obtain ⟨h0,h1,h2,h3⟩ := hWord
  obtain ⟨_hQ0,_hLow1,_hInitial,hForm2,hBack2Form⟩ :=
    growing_four_four_eight_ports q N hq
      (Nat.le_trans (by decide : 3 ≤ 5) hN) hGrow h0 h1 h2
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hDiv3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).1
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
  rw [h3,hForm2,hBack2Form] at hEq3
  have hPhase3 := scalar_nine_after_eight_seventeen
    (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (hq.2.2.1 3 (hIndex 3 (by decide)))
    (hLowBit 4 (by decide)) (hBit 3) (hBit 4) (hLowBit 3 (by decide))
    hDiv3 hStep3 hEq3
  have hForm3 : q 3 = 1 + 9 * carry q 4 ∧ backCarry q N 3 = carry q 4 := by
    rcases hPhase3 with ⟨hQ3,hLow4,hBack3⟩ | ⟨hQ3,hLow4,hBack3⟩
    · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack3.trans hLow4.symm⟩
    · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack3.trans hLow4.symm⟩
  have hDiv4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).1
  have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
  rw [hForm3.1,hForm3.2] at hEq4
  exact scalar_after_one_ten_le_eleven
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 4) (carry q 4)
    (hq.2.2.1 4 (hIndex 4 (by decide)))
    (hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide)) hDiv4 hEq4

theorem l_eight_growing_m_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧
      ((nextColumns q N 3 = 9 ∧
        (nextColumns q N 4 = 15 ∨ nextColumns q N 4 = 17 ∨
          nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)) ∨
       (nextColumns q N 3 = 14 ∧
        (nextColumns q N 4 = 14 ∨ nextColumns q N 4 = 17 ∨
          nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)))) :
    q 0 = 13 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 8 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 17 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 17 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      nextColumns q N 3 = 14 ∧
      ((nextColumns q N 4 = 14 ∧
        ((q 3 = 6 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
         (q 3 = 15 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1)) ∧
        ((q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
         (q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1)) ∧
        backCarry q N 5 ≤ 1) ∨
       (nextColumns q N 4 = 16 ∧ q 3 = 6 ∧ q 4 = 9 ∧
        carry q 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 3 = 0 ∧
        backCarry q N 4 = 1 ∧ backCarry q N 5 = 1)) := by
  obtain ⟨h0,h1,h2,hCases⟩ := hWord
  rcases hCases with ⟨h3,h4⟩ | ⟨h3,h4⟩
  · exact False.elim (scalar_high_not_le_eleven (nextColumns q N 4) h4
      (growing_l_4489_fifth_le_eleven q N hq hN hGrow ⟨h0,h1,h2,h3⟩))
  · obtain ⟨hQ0,hLow1,hInitial,hForm2,hBack2Form⟩ :=
      growing_four_four_eight_ports q N hq
        (Nat.le_trans (by decide : 3 ≤ 5) hN) hGrow h0 h1 h2
    have hIndex (a : Nat) (ha : a < 5) : a < N :=
      Nat.lt_of_lt_of_le ha hN
    have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
      carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
    have hBit (a : Nat) : backCarry q N a ≤ 1 :=
      carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
    have hDiv3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).1
    have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
    have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
    rw [h3,hForm2,hBack2Form] at hEq3
    have hPhase3 := scalar_fourteen_after_eight_seventeen
      (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
      (hq.2.2.1 3 (hIndex 3 (by decide)))
      (hLowBit 4 (by decide)) (hBit 3) (hBit 4) (hLowBit 3 (by decide))
      hDiv3 hStep3 hEq3
    have hForm3 : q 3 = 6 + 9 * carry q 4 ∧ backCarry q N 3 = carry q 4 := by
      rcases hPhase3 with ⟨hQ3,hLow4,hBack3⟩ | ⟨hQ3,hLow4,hBack3⟩
      · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
          hBack3.trans hLow4.symm⟩
      · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
          hBack3.trans hLow4.symm⟩
    have hDiv4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).1
    have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
    have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
    rw [hForm3.1,hForm3.2] at hEq4
    rcases h4 with h4 | h4 | h4 | h4
    · rw [h4] at hEq4
      have hPhase4 := scalar_fourteen_after_six_fifteen
        (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5) (carry q 4)
        (hq.2.2.1 4 (hIndex 4 (by decide)))
        (hLowBit 5 (by decide)) (hBit 4) (hBit 5) (hLowBit 4 (by decide))
        hDiv4 hStep4 hEq4
      exact ⟨hQ0,hLow1,hInitial,h3,
        Or.inl ⟨h4,hPhase3,hPhase4,hBit 5⟩⟩
    · exact False.elim (scalar_high_after_six_fifteen
        (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 4) (carry q 4)
        (Or.inl h4) (hq.2.2.1 4 (hIndex 4 (by decide)))
        (hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide)) hDiv4 hEq4)
    · rw [h4] at hEq4
      obtain ⟨hQ4,hLow5,hBack4,hBack5,hLow4⟩ := scalar_sixteen_after_six_fifteen
        (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5) (carry q 4)
        (hq.2.2.1 4 (hIndex 4 (by decide)))
        (hLowBit 5 (by decide)) (hBit 4) (hBit 5) (hLowBit 4 (by decide))
        hDiv4 hStep4 hEq4
      have hQ3 : q 3 = 6 := by
        simpa only [hLow4,Nat.mul_zero,Nat.add_zero] using hForm3.1
      have hBack3 : backCarry q N 3 = 0 := hForm3.2.trans hLow4
      exact ⟨hQ0,hLow1,hInitial,h3,
        Or.inr ⟨h4,hQ3,hQ4,hLow4,hLow5,hBack3,hBack4,hBack5⟩⟩
    · exact False.elim (scalar_high_after_six_fifteen
        (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 4) (carry q 4)
        (Or.inr h4) (hq.2.2.1 4 (hIndex 4 (by decide)))
        (hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide)) hDiv4 hEq4)

theorem l_eight_prefixes_growing_m_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (Q K : Nat)
    (hm : Canonical (orbit n (t - 1)) m Q)
    (hl : Canonical (orbit n t) l K) (hK : 5 ≤ K)
    (hWord : columnSum l K 0 = 4 ∧ columnSum l K 1 = 4 ∧
      columnSum l K 2 = 8 ∧
      ((columnSum l K 3 = 9 ∧
        (columnSum l K 4 = 15 ∨ columnSum l K 4 = 17 ∨
          columnSum l K 4 = 16 ∨ columnSum l K 4 = 18)) ∨
       (columnSum l K 3 = 14 ∧
        (columnSum l K 4 = 14 ∨ columnSum l K 4 = 17 ∨
          columnSum l K 4 = 16 ∨ columnSum l K 4 = 18)))) :
    6 ≤ K ∧ 5 ≤ Q ∧ nextWidth (columnSum m Q) Q = K ∧
      (∀ a, a < K → nextColumns (columnSum m Q) Q a = columnSum l K a) ∧
      (carry (columnSum m Q) Q = 1 →
        Q + 1 = K ∧
        (columnSum m Q) 0 = 13 ∧ carry (columnSum m Q) 1 = 1 ∧
      (((columnSum m Q) 1 = 0 ∧ (columnSum m Q) 2 = 8 ∧ carry (columnSum m Q) 2 = 0 ∧ carry (columnSum m Q) 3 = 0 ∧
        backCarry (columnSum m Q) Q 1 = 0 ∧ backCarry (columnSum m Q) Q 2 = 0) ∨
       ((columnSum m Q) 1 = 0 ∧ (columnSum m Q) 2 = 17 ∧ carry (columnSum m Q) 2 = 0 ∧ carry (columnSum m Q) 3 = 1 ∧
        backCarry (columnSum m Q) Q 1 = 0 ∧ backCarry (columnSum m Q) Q 2 = 1) ∨
       ((columnSum m Q) 1 = 9 ∧ (columnSum m Q) 2 = 17 ∧ carry (columnSum m Q) 2 = 1 ∧ carry (columnSum m Q) 3 = 1 ∧
        backCarry (columnSum m Q) Q 1 = 1 ∧ backCarry (columnSum m Q) Q 2 = 1)) ∧
      columnSum l K 3 = 14 ∧
      ((columnSum l K 4 = 14 ∧
        (((columnSum m Q) 3 = 6 ∧ carry (columnSum m Q) 4 = 0 ∧ backCarry (columnSum m Q) Q 3 = 0) ∨
         ((columnSum m Q) 3 = 15 ∧ carry (columnSum m Q) 4 = 1 ∧ backCarry (columnSum m Q) Q 3 = 1)) ∧
        (((columnSum m Q) 4 = 8 ∧ carry (columnSum m Q) 5 = 0 ∧ backCarry (columnSum m Q) Q 4 = 0) ∨
         ((columnSum m Q) 4 = 17 ∧ carry (columnSum m Q) 5 = 1 ∧ backCarry (columnSum m Q) Q 4 = 1)) ∧
        backCarry (columnSum m Q) Q 5 ≤ 1) ∨
       (columnSum l K 4 = 16 ∧ (columnSum m Q) 3 = 6 ∧ (columnSum m Q) 4 = 9 ∧
        carry (columnSum m Q) 4 = 0 ∧ carry (columnSum m Q) 5 = 0 ∧ backCarry (columnSum m Q) Q 3 = 0 ∧
        backCarry (columnSum m Q) Q 4 = 1 ∧ backCarry (columnSum m Q) Q 5 = 1))) := by
  have _positiveSeed : 0 < n := hn
  have hlA : Admissible K (columnSum l K) :=
    NormalizationBridge.canonical_admissible (orbit n t) l K hl
  have hTailLower : 14 ≤ columnSum l K 4 := by
    rcases hWord.2.2.2 with ⟨_h3,h4⟩ | ⟨_h3,h4⟩
    · rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> decide
    · rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> decide
  have hKNotFive : K ≠ 5 := by
    intro hFive
    have hSym : columnSum l K 0 = columnSum l K 4 := by
      simpa only [hFive] using hlA.2.2.2.1 0 hlA.1
    have hImpossible := hTailLower
    rw [← hSym,hWord.1] at hImpossible
    exact (by decide : ¬ (14 ≤ 4)) hImpossible
  have hK6 : 6 ≤ K := scalar_width_six K hK hKNotFive
  have hlNext : Canonical (orbit n ((t - 1) + 1)) l K := by
    rw [one_step_clock t ht]
    exact hl
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) m l Q K hm hlNext
  have hmA : Admissible Q (columnSum m Q) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) m Q hm
  have hQ5 : 5 ≤ Q := previous_width_lower (columnSum m Q) Q K 5 hK6 hWidth
  refine ⟨hK6,hQ5,hWidth,hMap,?_⟩
  intro hGrow
  have hQK : Q + 1 = K := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
  have hOutWord :
      nextColumns (columnSum m Q) Q 0 = 4 ∧
      nextColumns (columnSum m Q) Q 1 = 4 ∧
      nextColumns (columnSum m Q) Q 2 = 8 ∧
      ((nextColumns (columnSum m Q) Q 3 = 9 ∧
        (nextColumns (columnSum m Q) Q 4 = 15 ∨
          nextColumns (columnSum m Q) Q 4 = 17 ∨
          nextColumns (columnSum m Q) Q 4 = 16 ∨
          nextColumns (columnSum m Q) Q 4 = 18)) ∨
       (nextColumns (columnSum m Q) Q 3 = 14 ∧
        (nextColumns (columnSum m Q) Q 4 = 14 ∨
          nextColumns (columnSum m Q) Q 4 = 17 ∨
          nextColumns (columnSum m Q) Q 4 = 16 ∨
          nextColumns (columnSum m Q) Q 4 = 18))) := by
    rw [hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hK),
      hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hK),
      hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hK),
      hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK),
      hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)]
    exact hWord
  have hPorts := l_eight_growing_m_ports (columnSum m Q) Q hmA hQ5 hGrow hOutWord
  rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK),
    hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts
  exact ⟨hQK,hPorts⟩

/-- A fixed symmetric width10 regression retaining the M1=0 phase. -/
theorem growing_zero_second_regression :
    let q : Nat → Nat := fun i =>
      match i with
      | 0 => 13 | 1 => 0 | 2 => 8 | 3 => 6 | 4 => 8
      | 5 => 8 | 6 => 6 | 7 => 8 | 8 => 0 | 9 => 13 | _ => 0
    Admissible 10 q ∧ carry q 10 = 1 ∧ q 1 = 0 ∧
      nextColumns q 10 0 = 4 ∧ nextColumns q 10 1 = 4 ∧
      nextColumns q 10 2 = 8 ∧ nextColumns q 10 3 = 14 ∧
      nextColumns q 10 4 = 14 := by
  let q : Nat → Nat := fun i =>
      match i with
      | 0 => 13 | 1 => 0 | 2 => 8 | 3 => 6 | 4 => 8
      | 5 => 8 | 6 => 6 | 7 => 8 | 8 => 0 | 9 => 13 | _ => 0
  change Admissible 10 q ∧ carry q 10 = 1 ∧ q 1 = 0 ∧
    nextColumns q 10 0 = 4 ∧ nextColumns q 10 1 = 4 ∧
    nextColumns q 10 2 = 8 ∧ nextColumns q 10 3 = 14 ∧
    nextColumns q 10 4 = 14
  have hAdm : Admissible 10 q := by
    refine ⟨by decide,by decide,?_,?_,?_⟩
    · intro i hi
      rcases regression_index_cases i hi with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      rcases regression_index_cases i hi with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i _hi hCenter
      exact False.elim (regression_no_center i hCenter)
  exact ⟨hAdm,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms growing_l_4489_fifth_le_eleven
#print axioms l_eight_growing_m_ports
#print axioms l_eight_prefixes_growing_m_parents
#print axioms growing_zero_second_regression
end P196.Direct196Nongrowth.LEightPrefixesGrowingMParents

import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
For each supplied canonical K prefix [8,8,17] with one of the six stated tails,
the SAME predecessor L is nongrowing and has equal width. All ten correlated
coefficient/carry cases are retained. Every new coefficient scalar explicitly
includes the admissible bound18 and the relevant carry-bit bounds.
The t=1 boundary is included; no new caller guard or occurrence is asserted.
No inverse, rank certificate, enumeration or native result is imported.
-/

namespace P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents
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

private theorem fringe_nongrowing_equation (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :
    nextColumns q N i+10*(carry q (i+1)+backCarry q N i) =
      2*q i+carry q i+backCarry q N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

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

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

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

private theorem scalar_growing_eight_outer (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 8 + 10 * c = x + 1) :
    x = 17 ∧ c = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_eight_after_seventeen (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (_hz : z ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + z) / 10)
    (_he : 8 + 10 * (c + 1) = x + 17 + 1 + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨ (x = 9 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_seventeen_after_zero_nine (x c b p : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (_hb : b ≤ 1) (hp : p ≤ 1)
    (_hc : c = (x + p) / 10)
    (_he : 17 + 10 * (c + p) = x + 9 * p + p + b) : False := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;> omega

private theorem scalar_nongrowing_eight (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 8 + 10 * c = 2 * x + b) :
    x = 4 ∧ c = 0 ∧ b = 0 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_nongrowing_seventeen (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 17 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_nine_after_eight (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 9 + 10 * (c + 1) = 2 * x + b) :
    (x = 9 ∧ c = 0 ∧ b = 1) ∨ (x = 14 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fourteen_after_eight (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 14 + 10 * (c + 1) = 2 * x + b) :
    x = 17 ∧ c = 1 ∧ b = 0 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_tail_after_nine (u x c b : Nat)
    (hu : u = 10 ∨ u = 15 ∨ u = 13 ∨ u = 17)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + b) :
    c = 1 ∧
      ((u = 10 ∧ x = 15 ∧ b = 0) ∨
       (u = 15 ∧ x = 17 ∧ b = 1) ∨
       (u = 13 ∧ x = 16 ∧ b = 1) ∨
       (u = 17 ∧ x = 18 ∧ b = 1)) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_tail_after_fourteen (u x c b : Nat)
    (hu : u = 10 ∨ u = 15 ∨ u = 13 ∨ u = 17)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + 1 + b) :
    c = 1 ∧
      ((u = 10 ∧ x = 14 ∧ b = 1) ∨
       (u = 15 ∧ x = 17 ∧ b = 0) ∨
       (u = 13 ∧ x = 16 ∧ b = 0) ∨
       (u = 17 ∧ x = 18 ∧ b = 0)) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_tail_after_seventeen (u x c b : Nat)
    (hu : u = 5 ∨ u = 7)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 0 = (x + b) / 10)
    (_he : u + 10 * c = 2 * x + 1 + b) :
    c = 0 ∧ b = 0 ∧
      ((u = 5 ∧ x = 2) ∨ (u = 7 ∧ x = 3)) := by
  rcases hu with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem eight_eight_seventeen_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 3 ≤ N)
    (h0 : nextColumns q N 0 = 8) (h1 : nextColumns q N 1 = 8)
    (h2 : nextColumns q N 2 = 17) : carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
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
    obtain ⟨hQ0,hLow1⟩ := scalar_growing_eight_outer
      (q 0) (carry q 1) (backCarry q N 1)
      (hq.2.2.1 0 (hIndex 0 (by decide)))
      (hLowBit 1 (by decide)) (hBit 1) hDiv0 hStep0 hEq0
    have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
      rw [carry,hLow1]
    have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
    have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
    rw [h1,hQ0,hLow1,hBack0] at hEq1
    have hPhase := scalar_eight_after_seventeen
      (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
      (hq.2.2.1 1 (hIndex 1 (by decide)))
      (hLowBit 2 (by decide)) (hBit 1) (hBit 2) hDiv1 hStep1 hEq1
    have hForm : q 1 = 9 * carry q 2 ∧ backCarry q N 1 = carry q 2 := by
      rcases hPhase with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1⟩
      · exact ⟨by simp only [hQ1,hLow2,Nat.mul_zero,Nat.mul_one],hBack1.trans hLow2.symm⟩
      · exact ⟨by simp only [hQ1,hLow2,Nat.mul_zero,Nat.mul_one],hBack1.trans hLow2.symm⟩
    have hDiv2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).1
    have hEq2 := growing_balance q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
    rw [h2,hForm.1,hForm.2] at hEq2
    exact False.elim (scalar_seventeen_after_zero_nine
      (q 2) (carry q 3) (backCarry q N 2) (carry q 2)
      (hq.2.2.1 2 (hIndex 2 (by decide)))
      (hLowBit 3 (by decide)) (hBit 2) (hLowBit 2 (by decide)) hDiv2 hEq2)

private theorem nongrowing_k_six_ports (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 8) (h1 : nextColumns q N 1 = 8)
    (h2 : nextColumns q N 2 = 17)
    (hCases :
      ((nextColumns q N 3 = 9 ∧
        (nextColumns q N 4 = 10 ∨ nextColumns q N 4 = 15 ∨
          nextColumns q N 4 = 13 ∨ nextColumns q N 4 = 17)) ∨
       (nextColumns q N 3 = 14 ∧
        (nextColumns q N 4 = 5 ∨ nextColumns q N 4 = 7)))) :
    q 0 = 4 ∧ q 1 = 4 ∧ q 2 = 8 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 1 ∧
      ((nextColumns q N 3 = 9 ∧
        ((q 3 = 9 ∧ carry q 4 = 0 ∧ backCarry q N 4 = 1 ∧ carry q 5 = 1 ∧
          ((nextColumns q N 4 = 10 ∧ q 4 = 15 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 15 ∧ q 4 = 17 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 13 ∧ q 4 = 16 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 17 ∧ q 4 = 18 ∧ backCarry q N 5 = 1))) ∨
         (q 3 = 14 ∧ carry q 4 = 1 ∧ backCarry q N 4 = 1 ∧ carry q 5 = 1 ∧
          ((nextColumns q N 4 = 10 ∧ q 4 = 14 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 15 ∧ q 4 = 17 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 13 ∧ q 4 = 16 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 17 ∧ q 4 = 18 ∧ backCarry q N 5 = 0))))) ∨
       (nextColumns q N 3 = 14 ∧ q 3 = 17 ∧ carry q 4 = 1 ∧
         backCarry q N 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0 ∧
         ((nextColumns q N 4 = 5 ∧ q 4 = 2) ∨
          (nextColumns q N 4 = 7 ∧ q 4 = 3)))) := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hBound (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 8 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_nongrowing_eight
    (q 0) (carry q 1) (backCarry q N 1)
    (hBound 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1) hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 8 + 10 * carry q 2 = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_nongrowing_eight
    (q 1) (carry q 2) (backCarry q N 2)
    (hBound 1 (by decide)) (hLowBit 2 (by decide)) (hBit 2) hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = q 2 / 10 := by
    rw [carry,hLow2,Nat.add_zero]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 17 + 10 * carry q 3 = 2 * q 2 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_nongrowing_seventeen
    (q 2) (carry q 3) (backCarry q N 3)
    (hBound 2 (by decide)) (hLowBit 3 (by decide)) (hBit 3) hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = q 3 / 10 := by
    rw [carry,hLow3,Nat.add_zero]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [hBack3,hLow3] at hEq3
  have hEq3' : nextColumns q N 3 + 10 * (carry q 4 + 1) =
      2 * q 3 + backCarry q N 4 := by
    simpa only [Nat.add_zero] using hEq3
  rcases hCases with ⟨hOut3,hOut4⟩ | ⟨hOut3,hOut4⟩
  · rw [hOut3] at hEq3'
    have hPhase := scalar_nine_after_eight
      (q 3) (carry q 4) (backCarry q N 4)
      (hBound 3 (by decide)) (hLowBit 4 (by decide)) (hBit 4) hDiv3 hStep3 hEq3'
    rcases hPhase with ⟨hQ3,hLow4,hBack4⟩ | ⟨hQ3,hLow4,hBack4⟩
    · have hDiv4 : carry q 5 = q 4 / 10 := by
        rw [carry,hLow4,Nat.add_zero]
      have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
      rw [hBack4] at hStep4
      have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
      rw [hBack4,hLow4] at hEq4
      have hEq4' : nextColumns q N 4 + 10 * (carry q 5 + 1) =
          2 * q 4 + backCarry q N 5 := by
        simpa only [Nat.add_zero] using hEq4
      obtain ⟨hLow5,hTail⟩ := scalar_tail_after_nine
        (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
        hOut4 (hBound 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)
        hDiv4 hStep4 hEq4'
      exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3,
        Or.inl ⟨hOut3,Or.inl ⟨hQ3,hLow4,hBack4,hLow5,hTail⟩⟩⟩
    · have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
        rw [carry,hLow4]
      have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
      rw [hBack4] at hStep4
      have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
      rw [hBack4,hLow4] at hEq4
      obtain ⟨hLow5,hTail⟩ := scalar_tail_after_fourteen
        (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
        hOut4 (hBound 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)
        hDiv4 hStep4 hEq4
      exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3,
        Or.inl ⟨hOut3,Or.inr ⟨hQ3,hLow4,hBack4,hLow5,hTail⟩⟩⟩
  · rw [hOut3] at hEq3'
    obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_fourteen_after_eight
      (q 3) (carry q 4) (backCarry q N 4)
      (hBound 3 (by decide)) (hLowBit 4 (by decide)) (hBit 4) hDiv3 hStep3 hEq3'
    have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
      rw [carry,hLow4]
    have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
    rw [hBack4] at hStep4
    have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
    rw [hBack4,hLow4] at hEq4
    have hEq4' : nextColumns q N 4 + 10 * carry q 5 =
        2 * q 4 + 1 + backCarry q N 5 := by
      simpa only [Nat.add_zero] using hEq4
    obtain ⟨hLow5,hBack5,hTail⟩ := scalar_tail_after_seventeen
      (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
      hOut4 (hBound 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)
      hDiv4 hStep4 hEq4'
    exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3,
      Or.inr ⟨hOut3,hQ3,hLow4,hBack4,hLow5,hBack5,hTail⟩⟩

theorem k_six_prefixes_nongrowing_l_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (l k : Nat → Nat) (Q K : Nat)
    (hl : Canonical (orbit n (t - 1)) l Q)
    (hk : Canonical (orbit n t) k K) (hK : 5 ≤ K)
    (hWord : columnSum k K 0 = 8 ∧ columnSum k K 1 = 8 ∧
      columnSum k K 2 = 17 ∧
      ((columnSum k K 3 = 9 ∧
        (columnSum k K 4 = 10 ∨ columnSum k K 4 = 15 ∨
          columnSum k K 4 = 13 ∨ columnSum k K 4 = 17)) ∨
       (columnSum k K 3 = 14 ∧
        (columnSum k K 4 = 5 ∨ columnSum k K 4 = 7)))) :
    5 ≤ Q ∧ carry (columnSum l Q) Q = 0 ∧ Q = K ∧
      nextWidth (columnSum l Q) Q = K ∧
      (∀ a, a < K → nextColumns (columnSum l Q) Q a = columnSum k K a) ∧
      (columnSum l Q) 0 = 4 ∧ (columnSum l Q) 1 = 4 ∧ (columnSum l Q) 2 = 8 ∧
      carry (columnSum l Q) 1 = 0 ∧ carry (columnSum l Q) 2 = 0 ∧ carry (columnSum l Q) 3 = 0 ∧
      backCarry (columnSum l Q) Q 1 = 0 ∧ backCarry (columnSum l Q) Q 2 = 0 ∧ backCarry (columnSum l Q) Q 3 = 1 ∧
      ((columnSum k K 3 = 9 ∧
        (((columnSum l Q) 3 = 9 ∧ carry (columnSum l Q) 4 = 0 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 15 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 17 ∧ (columnSum l Q) 4 = 18 ∧ backCarry (columnSum l Q) Q 5 = 1))) ∨
         ((columnSum l Q) 3 = 14 ∧ carry (columnSum l Q) 4 = 1 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 14 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 17 ∧ (columnSum l Q) 4 = 18 ∧ backCarry (columnSum l Q) Q 5 = 0))))) ∨
       (columnSum k K 3 = 14 ∧ (columnSum l Q) 3 = 17 ∧ carry (columnSum l Q) 4 = 1 ∧
         backCarry (columnSum l Q) Q 4 = 0 ∧ carry (columnSum l Q) 5 = 0 ∧ backCarry (columnSum l Q) Q 5 = 0 ∧
         ((columnSum k K 4 = 5 ∧ (columnSum l Q) 4 = 2) ∨
          (columnSum k K 4 = 7 ∧ (columnSum l Q) 4 = 3)))) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hK0,hK1,hK2,hKCases⟩ := hWord
  have hkNext : Canonical (orbit n ((t - 1) + 1)) k K := by
    rw [one_step_clock t ht]
    exact hk
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) l k Q K hl hkNext
  have hlA : Admissible Q (columnSum l Q) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) l Q hl
  have hQ4 : 4 ≤ Q := previous_width_lower (columnSum l Q) Q K 4 hK hWidth
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hK)).trans hK0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hK)).trans hK1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hK)).trans hK2
  have hOutCases :
      ((nextColumns (columnSum l Q) Q 3 = 9 ∧
        (nextColumns (columnSum l Q) Q 4 = 10 ∨
          nextColumns (columnSum l Q) Q 4 = 15 ∨
          nextColumns (columnSum l Q) Q 4 = 13 ∨
          nextColumns (columnSum l Q) Q 4 = 17)) ∨
       (nextColumns (columnSum l Q) Q 3 = 14 ∧
        (nextColumns (columnSum l Q) Q 4 = 5 ∨
          nextColumns (columnSum l Q) Q 4 = 7))) := by
    rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK),
      hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)]
    exact hKCases
  have hZero := eight_eight_seventeen_nongrowing (columnSum l Q) Q hlA
    (Nat.le_trans (by decide : 3 ≤ 4) hQ4) hOut0 hOut1 hOut2
  have hQK : Q = K := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hQ5 : 5 ≤ Q := by
    rw [hQK]
    exact hK
  have hPorts := nongrowing_k_six_ports (columnSum l Q) Q hlA hQ5 hZero
    hOut0 hOut1 hOut2 hOutCases
  rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK),
    hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts
  exact ⟨hQ5,hZero,hQK,hWidth,hMap,hPorts⟩

#print axioms k_six_prefixes_nongrowing_l_parents
end P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents

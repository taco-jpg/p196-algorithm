import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The supplied canonical I prefixes [7,15,14,6,2/7] restrict the SAME J predecessor
to two nongrowing cases or twenty growing cases, with their full carry ports.
All twenty-two necessary cases are retained. Saved predecessor arrays serve
only as provenance; no inverse, rank or enumeration is imported.
-/

namespace P196.Direct196Nongrowth.ITwoPrefixesJParents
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

private theorem h_short_width (J : Nat) (_hJ : 5 ≤ J) (_hNot : ¬ 9 ≤ J) :
    J = 5 ∨ J = 6 ∨ J = 7 ∨ J = 8 := by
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

private theorem scalar_seven_nongrowing_outer (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 7 + 10 * c = 2 * x + b) :
    x = 3 ∧ c = 0 ∧ b = 1 := by
  rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fifteen_after_three (x c b : Nat)
    (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 15 + 10 * (c + 1) = 2 * x + b) :
    x = 17 ∧ c = 1 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fourteen_after_seventeen (x c b : Nat)
    (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 14 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 16 ∧ c = 1 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_six_after_sixteen (x c b : Nat)
    (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 6 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 12 ∧ c = 1 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_nongrowing_two_or_seven_tail (u x c b : Nat)
    (hu : u = 2 ∨ u = 7) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : u + 10 * (c + 1) = 2 * x + 1 + b) :
    c = 1 ∧ ((u = 2 ∧ x = 10 ∧ b = 1) ∨
      (u = 7 ∧ x = 13 ∧ b = 0)) := by
  rcases hu with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_growing_seven_outer (x c b : Nat)
    (hc : c ≤ 1) (hb : b ≤ 1) (hr : 1 = (x + b) / 10)
    (he : 7 + 10 * c = x + 1) :
    x = 16 ∧ c = 1 := by
  rcases scalar_bit_cases c hc with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fifteen_after_sixteen (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10) (hr : b = (x + z) / 10)
    (he : 15 + 10 * (c + 1) = x + 16 + 1 + b) :
    (x = 8 ∧ c = 0 ∧ b = 0) ∨ (x = 17 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fourteen_after_eight_phase (x c b z p : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + p) / 10) (hr : b = (x + z) / 10)
    (he : 14 + 10 * (c + p) = x + (8 + 9 * p) + p + b) :
    (x = 6 ∧ c = 0 ∧ b = 0) ∨ (x = 15 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_six_after_six_phase (x c b z p : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + p) / 10) (hr : b = (x + z) / 10)
    (he : 6 + 10 * (c + p) = x + (6 + 9 * p) + p + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨
      (p = 1 ∧ x = 9 ∧ c = 1 ∧ b = 1 ∧ z = 1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem cancel_ten_phase (u c p x b : Nat)
    (he : u + 10 * (c + p) = x + 9 * p + p + b) :
    u + 10 * c = x + b := by omega

private theorem scalar_growing_two_or_seven_tail (u x c b z : Nat)
    (hu : u = 2 ∨ u = 7) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hr : b = (x + z) / 10) (he : u + 10 * c = x + b) :
    (u = 2 ∧ ((x = 2 ∧ c = 0 ∧ b = 0) ∨
      (x = 11 ∧ c = 1 ∧ b = 1))) ∨
    (u = 7 ∧ ((x = 7 ∧ c = 0 ∧ b = 0) ∨
      (x = 16 ∧ c = 1 ∧ b = 1))) := by
  rcases hu with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem i_tail_distinct (u : Nat) (hu : u = 2 ∨ u = 7) :
    u ≠ 15 ∧ u ≠ 14 ∧ u ≠ 6 := by
  rcases hu with rfl | rfl <;> decide

private theorem i_width_nine (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 5 ≤ K)
    (h1 : q 1 = 15) (h2 : q 2 = 14) (h3 : q 3 = 6)
    (h4 : q 4 = 2 ∨ q 4 = 7) :
    9 ≤ K := by
  by_cases hEnough : 9 ≤ K
  · exact hEnough
  · have hTail := i_tail_distinct (q 4) h4
    rcases h_short_width K hK hEnough with rfl | rfl | rfl | rfl
    · have hs : q 1 = q 3 := hq.2.2.2.1 1 (by decide : 1 < 5)
      rw [h1,h3] at hs
      exact False.elim ((by decide : ¬ (15 : Nat) = 6) hs)
    · have hs : q 1 = q 4 := hq.2.2.2.1 1 (by decide : 1 < 6)
      exact False.elim (hTail.1 (hs.symm.trans h1))
    · have hs : q 2 = q 4 := hq.2.2.2.1 2 (by decide : 2 < 7)
      exact False.elim (hTail.2.1 (hs.symm.trans h2))
    · have hs : q 3 = q 4 := hq.2.2.2.1 3 (by decide : 3 < 8)
      exact False.elim (hTail.2.2 (hs.symm.trans h3))

private theorem nongrowing_i_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 15)
    (h2 : nextColumns q N 2 = 14) (h3 : nextColumns q N 3 = 6)
    (h4 : nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 7) :
    q 0 = 3 ∧ q 1 = 17 ∧ q 2 = 16 ∧ q 3 = 12 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧
      backCarry q N 3 = 1 ∧ backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 2 ∧ q 4 = 10 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 7 ∧ q 4 = 13 ∧ backCarry q N 5 = 0)) := by
  have hIndex (k : Nat) (hk : k < 5) : k < N :=
    Nat.lt_of_lt_of_le hk hN
  have hLowBit (k : Nat) (hk : k ≤ 5) : carry q k ≤ 1 :=
    carry_bounded q N hq.2.2.1 k (Nat.le_trans hk hN)
  have hBit (k : Nat) : backCarry q N k ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - k) (Nat.sub_le N k)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 7 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_seven_nongrowing_outer
    (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 15 + 10 * (carry q 2 + 1) = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_fifteen_after_three
    (q 1) (carry q 2) (backCarry q N 2)
    (hLowBit 2 (by decide)) (hBit 2) hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = (q 2 + 1) / 10 := by
    rw [carry,hLow2]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 14 + 10 * (carry q 3 + 1) = 2 * q 2 + 1 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_fourteen_after_seventeen
    (q 2) (carry q 3) (backCarry q N 3)
    (hLowBit 3 (by decide)) (hBit 3) hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = (q 3 + 1) / 10 := by
    rw [carry,hLow3]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [h3,hBack3,hLow3] at hEq3
  have hEq3' : 6 + 10 * (carry q 4 + 1) = 2 * q 3 + 1 + backCarry q N 4 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq3
  obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_six_after_sixteen
    (q 3) (carry q 4) (backCarry q N 4)
    (hLowBit 4 (by decide)) (hBit 4) hDiv3 hStep3 hEq3'
  have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
    rw [carry,hLow4]
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  rw [hBack4] at hStep4
  have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
  rw [hBack4,hLow4] at hEq4
  have hEq4' : nextColumns q N 4 + 10 * (carry q 5 + 1) =
      2 * q 4 + 1 + backCarry q N 5 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq4
  obtain ⟨hLow5,hTail⟩ := scalar_nongrowing_two_or_seven_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
    h4 (hLowBit 5 (by decide)) (hBit 5) hDiv4 hStep4 hEq4'
  exact ⟨hQ0,hQ1,hQ2,hQ3,hLow1,hLow2,hLow3,hLow4,hLow5,
    hBack1,hBack2,hBack3,hBack4,hTail⟩

private theorem growing_i_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 15)
    (h2 : nextColumns q N 2 = 14) (h3 : nextColumns q N 3 = 6)
    (h4 : nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 7) :
    q 0 = 16 ∧ carry q 1 = 1 ∧
      ((q 1 = 8 ∧ carry q 2 = 0 ∧ backCarry q N 1 = 0) ∨
       (q 1 = 17 ∧ carry q 2 = 1 ∧ backCarry q N 1 = 1)) ∧
      ((((q 2 = 6 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
         (q 2 = 15 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) ∧
        q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0 ∧
        ((nextColumns q N 4 = 2 ∧
          ((q 4 = 2 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
           (q 4 = 11 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1))) ∨
        (nextColumns q N 4 = 7 ∧
          ((q 4 = 7 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
           (q 4 = 16 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1))))) ∨
       (q 2 = 15 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1 ∧
        q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧
        backCarry q N 4 = 1 ∧ carry q 5 = 1 ∧
        ((nextColumns q N 4 = 2 ∧ q 4 = 11) ∨ (nextColumns q N 4 = 7 ∧ q 4 = 16)))) := by
  have hIndex (k : Nat) (hk : k < 5) : k < N :=
    Nat.lt_of_lt_of_le hk hN
  have hLowBit (k : Nat) (hk : k ≤ 5) : carry q k ≤ 1 :=
    carry_bounded q N hq.2.2.1 k (Nat.le_trans hk hN)
  have hBit (k : Nat) : backCarry q N k ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - k) (Nat.sub_le N k)
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hEq0
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_seven_outer
    (q 0) (carry q 1) (backCarry q N 1)
    (hLowBit 1 (by decide)) (hBit 1) hStep0 hEq0
  obtain ⟨hDiv1,hStep1⟩ := fringe_carry_equations q N 1 hq (hIndex 1 (by decide))
  rw [hLow1] at hDiv1
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
    q 1 + q 0 + carry q 1 + backCarry q N 1 at hEq1
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hPhaseOne := scalar_fifteen_after_sixteen
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hq.2.2.1 1 (hIndex 1 (by decide))) (hLowBit 2 (by decide))
    (hBit 1) (hBit 2) hDiv1 hStep1 hEq1
  have hPreviousOne : q 1 = 8 + 9 * carry q 2 := by
    rcases hPhaseOne with ⟨hx,hc,_hb⟩ | ⟨hx,hc,_hb⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackOneEq : backCarry q N 1 = carry q 2 := by
    rcases hPhaseOne with ⟨_hx,hc,hb⟩ | ⟨_hx,hc,hb⟩
    · exact hb.trans hc.symm
    · exact hb.trans hc.symm
  obtain ⟨hDiv2,hStep2⟩ := fringe_carry_equations q N 2 hq (hIndex 2 (by decide))
  have hEq2 := growing_balance q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
  change nextColumns q N 2 + 10 * (carry q 3 + backCarry q N 1) =
    q 2 + q 1 + carry q 2 + backCarry q N 2 at hEq2
  rw [h2,hPreviousOne,hBackOneEq] at hEq2
  have hPhaseTwo := scalar_fourteen_after_eight_phase
    (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (hq.2.2.1 2 (hIndex 2 (by decide))) (hLowBit 3 (by decide))
    (hLowBit 2 (by decide)) (hBit 2) (hBit 3) hDiv2 hStep2 hEq2
  have hPreviousTwo : q 2 = 6 + 9 * carry q 3 := by
    rcases hPhaseTwo with ⟨hx,hc,_hb⟩ | ⟨hx,hc,_hb⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackTwoEq : backCarry q N 2 = carry q 3 := by
    rcases hPhaseTwo with ⟨_hx,hc,hb⟩ | ⟨_hx,hc,hb⟩
    · exact hb.trans hc.symm
    · exact hb.trans hc.symm
  obtain ⟨hDiv3,hStep3⟩ := fringe_carry_equations q N 3 hq (hIndex 3 (by decide))
  have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
  change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
    q 3 + q 2 + carry q 3 + backCarry q N 3 at hEq3
  rw [h3,hPreviousTwo,hBackTwoEq] at hEq3
  have hPhaseThree := scalar_six_after_six_phase
    (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (hq.2.2.1 3 (hIndex 3 (by decide))) (hLowBit 4 (by decide))
    (hLowBit 3 (by decide)) (hBit 3) (hBit 4) hDiv3 hStep3 hEq3
  have hPreviousThree : q 3 = 9 * carry q 4 := by
    rcases hPhaseThree with ⟨hx,hc,_hb⟩ | ⟨_hp,hx,hc,_hb,_hz⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackThreeEq : backCarry q N 3 = carry q 4 := by
    rcases hPhaseThree with ⟨_hx,hc,hb⟩ | ⟨_hp,_hx,hc,hb,_hz⟩
    · exact hb.trans hc.symm
    · exact hb.trans hc.symm
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
  change nextColumns q N 4 + 10 * (carry q 5 + backCarry q N 3) =
    q 4 + q 3 + carry q 4 + backCarry q N 4 at hEq4
  rw [hPreviousThree,hBackThreeEq] at hEq4
  have hEq4' := cancel_ten_phase (nextColumns q N 4) (carry q 5)
    (carry q 4) (q 4) (backCarry q N 4) hEq4
  have hTail := scalar_growing_two_or_seven_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5)
    h4 (hLowBit 5 (by decide)) (hBit 4) (hBit 5) hStep4 hEq4'
  refine ⟨hQ0,hLow1,hPhaseOne,?_⟩
  rcases hPhaseThree with ⟨hQ3,hLow4,hBack3⟩ |
    ⟨hLow3,hQ3,hLow4,hBack3,hBack4⟩
  · exact Or.inl ⟨hPhaseTwo,hQ3,hLow4,hBack3,hTail⟩
  · have hQ2 : q 2 = 15 := by simpa only [hLow3] using hPreviousTwo
    have hBack2 : backCarry q N 2 = 1 := hBackTwoEq.trans hLow3
    have hHighTail : carry q 5 = 1 ∧
        ((nextColumns q N 4 = 2 ∧ q 4 = 11) ∨
         (nextColumns q N 4 = 7 ∧ q 4 = 16)) := by
      rcases hTail with ⟨hu,hCases⟩ | ⟨hu,hCases⟩
      · rcases hCases with ⟨hx,hc,hb⟩ | ⟨hx,hc,hb⟩
        · exact False.elim ((by decide : ¬ (0 : Nat) = 1) (hb.symm.trans hBack4))
        · exact ⟨hc,Or.inl ⟨hu,hx⟩⟩
      · rcases hCases with ⟨hx,hc,hb⟩ | ⟨hx,hc,hb⟩
        · exact False.elim ((by decide : ¬ (0 : Nat) = 1) (hb.symm.trans hBack4))
        · exact ⟨hc,Or.inr ⟨hu,hx⟩⟩
    exact Or.inr ⟨hQ2,hLow3,hBack2,hQ3,hLow4,hBack3,hBack4,
      hHighTail.1,hHighTail.2⟩

theorem i_two_prefixes_j_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (j i : Nat → Nat) (J K : Nat)
    (hj : Canonical (orbit n (t - 1)) j J)
    (hi : Canonical (orbit n t) i K) (hK : 5 ≤ K)
    (hWord : columnSum i K 0 = 7 ∧ columnSum i K 1 = 15 ∧
      columnSum i K 2 = 14 ∧ columnSum i K 3 = 6 ∧
      (columnSum i K 4 = 2 ∨ columnSum i K 4 = 7)) :
    9 ≤ K ∧ 8 ≤ J ∧
      nextWidth (columnSum j J) J = K ∧
      (∀ k, k < K → nextColumns (columnSum j J) J k = columnSum i K k) ∧
      backCarry (columnSum j J) J 5 ≤ 1 ∧
      ((carry (columnSum j J) J = 0 ∧ J = K ∧
        ((columnSum j J) 0 = 3 ∧ (columnSum j J) 1 = 17 ∧ (columnSum j J) 2 = 16 ∧ (columnSum j J) 3 = 12 ∧
      carry (columnSum j J) 1 = 0 ∧ carry (columnSum j J) 2 = 1 ∧ carry (columnSum j J) 3 = 1 ∧
      carry (columnSum j J) 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
      backCarry (columnSum j J) J 1 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
      backCarry (columnSum j J) J 3 = 1 ∧ backCarry (columnSum j J) J 4 = 1 ∧
      ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 10 ∧ backCarry (columnSum j J) J 5 = 1) ∨
       (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 13 ∧ backCarry (columnSum j J) J 5 = 0)))) ∨
       (carry (columnSum j J) J = 1 ∧ K = J + 1 ∧
        ((columnSum j J) 0 = 16 ∧ carry (columnSum j J) 1 = 1 ∧
      (((columnSum j J) 1 = 8 ∧ carry (columnSum j J) 2 = 0 ∧ backCarry (columnSum j J) J 1 = 0) ∨
       ((columnSum j J) 1 = 17 ∧ carry (columnSum j J) 2 = 1 ∧ backCarry (columnSum j J) J 1 = 1)) ∧
      (((((columnSum j J) 2 = 6 ∧ carry (columnSum j J) 3 = 0 ∧ backCarry (columnSum j J) J 2 = 0) ∨
         ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1)) ∧
        (columnSum j J) 3 = 0 ∧ carry (columnSum j J) 4 = 0 ∧ backCarry (columnSum j J) J 3 = 0 ∧
        ((columnSum i K 4 = 2 ∧
          (((columnSum j J) 4 = 2 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 11 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))) ∨
        (columnSum i K 4 = 7 ∧
          (((columnSum j J) 4 = 7 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 16 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))))) ∨
       ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
        (columnSum j J) 3 = 9 ∧ carry (columnSum j J) 4 = 1 ∧ backCarry (columnSum j J) J 3 = 1 ∧
        backCarry (columnSum j J) J 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
        ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 11) ∨ (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 16))))))) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hI0,hI1,hI2,hI3,hITail⟩ := hWord
  have hiA : Admissible K (columnSum i K) :=
    NormalizationBridge.canonical_admissible (orbit n t) i K hi
  have hKNine := i_width_nine (columnSum i K) K hiA hK hI1 hI2 hI3 hITail
  have hiNext : Canonical (orbit n ((t - 1) + 1)) i K := by
    rw [one_step_clock t ht]
    exact hi
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) j i J K hj hiNext
  have hJEight : 8 ≤ J :=
    previous_width_lower (columnSum j J) J K 8 hKNine hWidth
  have hJFive : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 8) hJEight
  have hjA : Admissible J (columnSum j J) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) j J hj
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hK)).trans hI0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hK)).trans hI1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hK)).trans hI2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK)).trans hI3
  have hOut4 : nextColumns (columnSum j J) J 4 = 2 ∨
      nextColumns (columnSum j J) J 4 = 7 := by
    rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)]
    exact hITail
  refine ⟨hKNine,hJEight,hWidth,hMap,
    backCarry_bounded (columnSum j J) J 5 hjA.2.2.1,?_⟩
  by_cases hZero : carry (columnSum j J) J = 0
  · have hSame : J = K := by
      simpa only [nextWidth,hZero,if_pos] using hWidth
    have hPorts := nongrowing_i_prefix_ports (columnSum j J) J hjA hJFive
      hZero hOut0 hOut1 hOut2 hOut3 hOut4
    rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts
    exact Or.inl ⟨hZero,hSame,hPorts⟩
  · have hGrow : carry (columnSum j J) J = 1 :=
      bit_one (carry (columnSum j J) J)
        (carry_bounded (columnSum j J) J hjA.2.2.1 J (Nat.le_refl J)) hZero
    have hNext : K = J + 1 := hWidth.symm.trans (by
      simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
    have hPorts := growing_i_prefix_ports (columnSum j J) J hjA hJFive
      hGrow hOut0 hOut1 hOut2 hOut3 hOut4
    rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts
    exact Or.inr ⟨hGrow,hNext,hPorts⟩

#print axioms i_two_prefixes_j_parents
end P196.Direct196Nongrowth.ITwoPrefixesJParents

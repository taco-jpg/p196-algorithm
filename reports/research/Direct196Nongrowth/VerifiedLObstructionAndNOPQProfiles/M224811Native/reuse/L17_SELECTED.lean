import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at construction.
The SAME predecessor of the supplied canonical [4,4,8,17,2/3] row is
nongrowing, of equal width, with prefix [2,2,4,8,11]. The two last reflected
carry phases remain correlated with the supplied last coefficient.
The growing phase is excluded by symbolic carry equations, without a finite
inverse search, occurrence premise, extra guard, or changed caller assumption.
-/
namespace P196.Direct196Nongrowth.LFourFourEightSeventeenSmallParents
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

private theorem scalar_four (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 4 + 10 * c = 2 * x + b) :
    x = 2 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_eight (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 8 + 10 * c = 2 * x + b) :
    x = 4 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_growing_four (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 4 + 10 * c = x + 1) :
    x = 13 ∧ c = 1 := by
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

private theorem scalar_bit_cases (b : Nat) (hb : b ≤ 1) :
    b = 0 ∨ b = 1 := by omega

private theorem scalar_nongrowing_seventeen (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 17 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega


private theorem scalar_growing_four_after_thirteen (x c b z : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hz : z ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + z) / 10)
    (_he : 10 * c = x + b) :
    x = 9 * c ∧ b = c := by
  omega

private theorem scalar_growing_eight_after_phase (x c b z h : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hz : z ≤ 1) (_hh : h ≤ 1)
    (_hc : c = (x + h) / 10) (_hr : b = (x + z) / 10)
    (_he : 8 + 10 * c = x + b) :
    x = 8 + 9 * c ∧ b = c := by
  omega

private theorem scalar_growing_seventeen_after_phase (x c b z h : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hz : z ≤ 1) (_hh : h ≤ 1)
    (_hc : c = (x + h) / 10) (_hr : b = (x + z) / 10)
    (_he : 9 + 10 * c = x + b) :
    x = 9 + 9 * c ∧ b = c := by
  omega

private theorem scalar_small_after_nine_phase_impossible (u x c h b : Nat)
    (_hu : u ≤ 3) (_hx : x ≤ 18) (_hcBit : c ≤ 1)
    (_hh : h ≤ 1) (_hb : b ≤ 1)
    (_hc : c = (x + h) / 10)
    (_he : u + 10 * c = x + 9 + b) : False := by
  omega

private theorem scalar_nongrowing_small_tail (u x c b : Nat)
    (_hu : u = 2 ∨ u = 3)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + b) :
    x = 11 ∧ c = 1 ∧ ((u = 2 ∧ b = 0) ∨ (u = 3 ∧ b = 1)) := by
  omega

private theorem output_width (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 4) (h1 : q 1 = 4) (h2 : q 2 = 8)
    (h3 : q 3 = 17) (h4 : q 4 = 2 ∨ q 4 = 3) : 9 ≤ L := by
  have hCases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L := by omega
  have hs := hq.2.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)
  rcases hCases with rfl | rfl | rfl | rfl | hNine
  · have hMirror : q 4 = q 0 := hs
    omega
  · have hMirror : q 4 = q 1 := hs
    omega
  · have hMirror : q 4 = q 2 := hs
    omega
  · have hMirror : q 4 = q 3 := hs
    omega
  · exact hNine

private theorem cancel_outer_thirteen (x c b : Nat)
    (he : 4 + 10 * (c + 1) = x + 13 + 1 + b) :
    10 * c = x + b := by
  omega

private theorem cancel_zero_phase (x c h b : Nat)
    (he : 8 + 10 * (c + h) = x + 9 * h + h + b) :
    8 + 10 * c = x + b := by
  omega

private theorem cancel_eight_phase (x c h b : Nat)
    (he : 17 + 10 * (c + h) = x + (8 + 9 * h) + h + b) :
    9 + 10 * c = x + b := by
  omega

private theorem cancel_nine_phase (u x c h b : Nat)
    (he : u + 10 * (c + h) = x + (9 + 9 * h) + h + b) :
    u + 10 * c = x + 9 + b := by
  omega

theorem no_growing_l_44817_two_three (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) (h3 : nextColumns q N 3 = 17)
    (h4 : nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 3) : False := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hBound (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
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
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_four
    (q 0) (carry q 1) (backCarry q N 1)
    (hBound 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1)
    hDiv0 hStep0 hEq0
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 :=
    cancel_outer_thirteen (q 1) (carry q 2) (backCarry q N 1) hEq1
  have hForm1 := scalar_growing_four_after_thirteen
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hBound 1 (by decide)) (hLowBit 2 (by decide)) (hBit 1) (hBit 2)
    hDiv1 hStep1 hEq1'
  have hDiv2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).1
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  have hEq2 := growing_balance q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
  rw [h2,hForm1.1,hForm1.2] at hEq2
  have hEq2' : 8 + 10 * carry q 3 = q 2 + backCarry q N 2 :=
    cancel_zero_phase (q 2) (carry q 3) (carry q 2) (backCarry q N 2) hEq2
  have hForm2 := scalar_growing_eight_after_phase
    (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (hBound 2 (by decide)) (hLowBit 3 (by decide)) (hBit 2) (hBit 3)
    (hLowBit 2 (by decide)) hDiv2 hStep2 hEq2'
  have hDiv3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).1
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
  rw [h3,hForm2.1,hForm2.2] at hEq3
  have hEq3' : 9 + 10 * carry q 4 = q 3 + backCarry q N 3 :=
    cancel_eight_phase (q 3) (carry q 4) (carry q 3) (backCarry q N 3) hEq3
  have hForm3 := scalar_growing_seventeen_after_phase
    (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (hBound 3 (by decide)) (hLowBit 4 (by decide)) (hBit 3) (hBit 4)
    (hLowBit 3 (by decide)) hDiv3 hStep3 hEq3'
  have hDiv4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).1
  have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
  rw [hForm3.1,hForm3.2] at hEq4
  have hEq4' : nextColumns q N 4 + 10 * carry q 5 =
      q 4 + 9 + backCarry q N 4 :=
    cancel_nine_phase (nextColumns q N 4) (q 4) (carry q 5)
      (carry q 4) (backCarry q N 4) hEq4
  have hSmall : nextColumns q N 4 ≤ 3 := by omega
  exact scalar_small_after_nine_phase_impossible
    (nextColumns q N 4) (q 4) (carry q 5) (carry q 4) (backCarry q N 4)
    hSmall (hBound 4 (by decide)) (hLowBit 5 (by decide))
    (hLowBit 4 (by decide)) (hBit 4) hDiv4 hEq4'

private theorem nongrowing_ports (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) (h3 : nextColumns q N 3 = 17)
    (h4 : nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 3) :
    q 0 = 2 ∧ q 1 = 2 ∧ q 2 = 4 ∧ q 3 = 8 ∧ q 4 = 11 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = 0 ∧ carry q 5 = 1 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 2 ∧ backCarry q N 5 = 0) ∨
       (nextColumns q N 4 = 3 ∧ backCarry q N 5 = 1)) := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hBound (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 4 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_four
    (q 0) (carry q 1) (backCarry q N 1)
    (hBound 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1)
    hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 4 + 10 * carry q 2 = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_four
    (q 1) (carry q 2) (backCarry q N 2)
    (hBound 1 (by decide)) (hLowBit 2 (by decide)) (hBit 2)
    hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = q 2 / 10 := by
    rw [carry,hLow2,Nat.add_zero]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 8 + 10 * carry q 3 = 2 * q 2 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_eight
    (q 2) (carry q 3) (backCarry q N 3)
    (hBound 2 (by decide)) (hLowBit 3 (by decide)) (hBit 3)
    hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = q 3 / 10 := by
    rw [carry,hLow3,Nat.add_zero]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [h3,hBack3,hLow3] at hEq3
  have hEq3' : 17 + 10 * carry q 4 = 2 * q 3 + backCarry q N 4 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq3
  obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_nongrowing_seventeen
    (q 3) (carry q 4) (backCarry q N 4)
    (hBound 3 (by decide)) (hLowBit 4 (by decide)) (hBit 4)
    hDiv3 hStep3 hEq3'
  have hDiv4 : carry q 5 = q 4 / 10 := by
    rw [carry,hLow4,Nat.add_zero]
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  rw [hBack4] at hStep4
  have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
  rw [hBack4,hLow4] at hEq4
  have hEq4' : nextColumns q N 4 + 10 * (carry q 5 + 1) =
      2 * q 4 + backCarry q N 5 := by
    simpa only [Nat.add_zero] using hEq4
  obtain ⟨hQ4,hLow5,hTail⟩ := scalar_nongrowing_small_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
    h4 (hBound 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)
    hDiv4 hStep4 hEq4'
  exact ⟨hQ0,hQ1,hQ2,hQ3,hQ4,hLow1,hLow2,hLow3,hLow4,hLow5,
    hBack1,hBack2,hBack3,hBack4,hTail⟩

theorem l_44817_two_three_same_m
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 17 ∧
      (columnSum l L 4 = 2 ∨ columnSum l L 4 = 3)) :
    9 ≤ L ∧ 9 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧
      columnSum m M 2 = 4 ∧ columnSum m M 3 = 8 ∧ columnSum m M 4 = 11 ∧
      carry (columnSum m M) 1 = 0 ∧ carry (columnSum m M) 2 = 0 ∧
      carry (columnSum m M) 3 = 0 ∧ carry (columnSum m M) 4 = 0 ∧
      carry (columnSum m M) 5 = 1 ∧
      backCarry (columnSum m M) M 1 = 0 ∧ backCarry (columnSum m M) M 2 = 0 ∧
      backCarry (columnSum m M) M 3 = 0 ∧ backCarry (columnSum m M) M 4 = 1 ∧
      ((columnSum l L 4 = 2 ∧ backCarry (columnSum m M) M 5 = 0) ∨
       (columnSum l L 4 = 3 ∧ backCarry (columnSum m M) M 5 = 1)) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hlNext : Canonical (orbit n ((t - 1) + 1)) l L := by
    rw [one_step_clock t ht]
    exact hl
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) m l M L hm hlNext
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm
  have hlA : Admissible L (columnSum l L) :=
    NormalizationBridge.canonical_admissible (orbit n t) l L hl
  have hL9 := output_width (columnSum l L) L hlA hL h0 h1 h2 h3 h4
  have hM8 : 8 ≤ M := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hL)).trans h0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hL)).trans h1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hL)).trans h2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hL)).trans h3
  have hOut4 : nextColumns (columnSum m M) M 4 = 2 ∨
      nextColumns (columnSum m M) M 4 = 3 := by
    rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)]
    exact h4
  have hZero : carry (columnSum m M) M = 0 := by
    by_cases hz : carry (columnSum m M) M = 0
    · exact hz
    · have hGrow := bit_one (carry (columnSum m M) M)
        (carry_bounded (columnSum m M) M hmA.2.2.1 M (Nat.le_refl M)) hz
      exact False.elim (no_growing_l_44817_two_three
        (columnSum m M) M hmA hM5 hGrow hOut0 hOut1 hOut2 hOut3 hOut4)
  have hML : M = L := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hM9 : 9 ≤ M := by
    rw [hML]
    exact hL9
  have hPorts := nongrowing_ports (columnSum m M) M hmA hM5 hZero
    hOut0 hOut1 hOut2 hOut3 hOut4
  rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)] at hPorts
  exact ⟨hL9,hM9,hZero,hML,hWidth,hMap,hPorts⟩

#print axioms no_growing_l_44817_two_three
#print axioms l_44817_two_three_same_m
end P196.Direct196Nongrowth.LFourFourEightSeventeenSmallParents

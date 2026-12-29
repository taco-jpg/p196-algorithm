import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Both phases of predecessors of exactly M[2,2,4,7,7/8/9] are retained.
The nongrowing phase has four correlated tails; the growing phase has three
initial phases, two fourth-coefficient phases and two fifth-coefficient phases
for each selected output tail. This is36 factorized necessary profiles.
The zero second coefficient is preserved. In the growing phase reflected5
remains free within its bit bound; no occurrence or sufficiency is asserted.
The canonical theorem uses the supplied witnesses at t-1/t and includes t=1.
No inverse enumeration, rank certificate or native computation is imported.
-/

namespace P196.Direct196Nongrowth.M2247LowNParents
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

private theorem even_nongrowing_ports
    (q : Nat → Nat) (N i a : Nat) (hq : Admissible N q) (hi : i < N)
    (hZero : carry q N = 0) (hLow : carry q i = 0)
    (hBack : backCarry q N i = 0) (hOut : nextColumns q N i = 2 * a) :
    q i = a ∧ carry q (i + 1) = 0 ∧ backCarry q N (i + 1) = 0 := by
  have hIndex : N - 1 - i = N - (i + 1) := by omega
  have hPorts := DecimalPrefixObstruction.even_no_overflow_inverse
    q N i a hq hi hZero hLow hBack hOut
  simpa only [backCarry,hIndex] using hPorts

private theorem scalar_nongrowing_seven (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 7 + 10 * c = 2 * x + b) :
    x = 3 ∧ c = 0 ∧ b = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_nongrowing_low_tail (u x c b : Nat)
    (hu : u = 7 ∨ u = 8 ∨ u = 9)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + b) :
    (u = 7 ∧ x = 13 ∧ c = 1 ∧ b = 1) ∨
      (u = 8 ∧ x = 14 ∧ c = 1 ∧ b = 0) ∨
      (u = 9 ∧ x = 9 ∧ c = 0 ∧ b = 1) ∨
      (u = 9 ∧ x = 14 ∧ c = 1 ∧ b = 1) := by
  rcases hu with rfl | rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_growing_two_outer (x c b : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 2 + 10 * c = x + 1) :
    x = 11 ∧ c = 1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_two_after_eleven (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + z) / 10)
    (_he : 2 + 10 * (c + 1) = x + 11 + 1 + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨
      (x = 9 ∧ c = 1 ∧ b = 1 ∧ z = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;>
    rcases scalar_bit_cases z hz with rfl | rfl <;> omega

private theorem scalar_four_after_zero_nine (x c b z p : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hp : p ≤ 1)
    (_hc : c = (x + p) / 10) (_hr : b = (x + z) / 10)
    (_he : 4 + 10 * (c + p) = x + 9 * p + p + b) :
    (x = 4 ∧ c = 0 ∧ b = 0) ∨
      (x = 13 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_seven_after_four_thirteen (x c b z r : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1)
    (_hz : z ≤ 1) (hrBit : r ≤ 1)
    (_hc : c = (x + r) / 10) (_hr : b = (x + z) / 10)
    (_he : 7 + 10 * (c + r) = x + (4 + 9 * r) + r + b) :
    (x = 3 ∧ c = 0 ∧ b = 0) ∨
      (x = 12 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases r hrBit with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_reflected_windows (x b z : Nat)
    (_hx : x ≤ 18) (hb : b ≤ 1) (hz : z ≤ 1)
    (_hr : b = (x + z) / 10) :
    10 * b ≤ x + 1 ∧ x < 10 * (b + 1) := by
  rcases scalar_bit_cases b hb with rfl | rfl <;>
    rcases scalar_bit_cases z hz with rfl | rfl <;> omega

private theorem scalar_growing_low_tail (u x c b s : Nat)
    (hu : u = 7 ∨ u = 8 ∨ u = 9)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hs : s ≤ 1)
    (_hc : c = (x + s) / 10)
    (_hrLow : 10 * b ≤ x + 1) (_hrHigh : x < 10 * (b + 1))
    (_he : u + 10 * (c + s) = x + (3 + 9 * s) + s + b) :
    (x = u - 3 ∧ c = 0 ∧ b = 0) ∨
      (x = u + 6 ∧ c = 1 ∧ b = 1) := by
  rcases hu with rfl | rfl | rfl <;>
    rcases scalar_bit_cases s hs with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_width_six (K : Nat) (hK : 5 ≤ K) (hne : K ≠ 5) :
    6 ≤ K := by omega

private theorem nongrowing_2247_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N = 0) (hWord : nextColumns q N 0 = 2 ∧ nextColumns q N 1 = 2 ∧
      nextColumns q N 2 = 4 ∧ nextColumns q N 3 = 7 ∧
      (nextColumns q N 4 = 7 ∨ nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 3 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧
      backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 7 ∧ q 4 = 13 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 8 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1)) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  obtain ⟨hQ0,hLow1,hBack1⟩ := even_nongrowing_ports
    q N 0 1 hq (hIndex 0 (by decide)) hZero rfl hBack0 h0
  obtain ⟨hQ1,hLow2,hBack2⟩ := even_nongrowing_ports
    q N 1 1 hq (hIndex 1 (by decide)) hZero hLow1 hBack1 h1
  obtain ⟨hQ2,hLow3,hBack3⟩ := even_nongrowing_ports
    q N 2 2 hq (hIndex 2 (by decide)) hZero hLow2 hBack2 h2
  have hDiv3 : carry q 4 = q 3 / 10 := by
    rw [carry,hLow3,Nat.add_zero]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [h3,hLow3,hBack3] at hEq3
  have hEq3' : 7 + 10 * carry q 4 = 2 * q 3 + backCarry q N 4 := by
    simpa only [Nat.add_zero] using hEq3
  obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_nongrowing_seven
    (q 3) (carry q 4) (backCarry q N 4)
    (hq.2.2.1 3 (hIndex 3 (by decide)))
    (hLowBit 4 (by decide)) (hBit 4) hDiv3 hStep3 hEq3'
  have hDiv4 : carry q 5 = q 4 / 10 := by
    rw [carry,hLow4,Nat.add_zero]
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  rw [hBack4] at hStep4
  have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
  rw [hLow4,hBack4] at hEq4
  have hEq4' : nextColumns q N 4 + 10 * (carry q 5 + 1) =
      2 * q 4 + backCarry q N 5 := by
    simpa only [Nat.add_zero] using hEq4
  have hTail := scalar_nongrowing_low_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
    h4 (hq.2.2.1 4 (hIndex 4 (by decide)))
    (hLowBit 5 (by decide)) (hBit 5) hDiv4 hStep4 hEq4'
  exact ⟨hQ0,hQ1,hQ2,hQ3,hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,hBack4,hTail⟩

private theorem growing_2247_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1) (hWord : nextColumns q N 0 = 2 ∧ nextColumns q N 1 = 2 ∧
      nextColumns q N 2 = 4 ∧ nextColumns q N 3 = 7 ∧
      (nextColumns q N 4 = 7 ∨ nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    q 0 = 11 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 4 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 13 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 13 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      ((q 3 = 3 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
       (q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1)) ∧
      ((q 4 = nextColumns q N 4 - 3 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
       (q 4 = nextColumns q N 4 + 6 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1)) ∧
      backCarry q N 5 ≤ 1 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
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
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_two_outer
    (q 0) (carry q 1) (backCarry q N 1)
    (hq.2.2.1 0 (hIndex 0 (by decide)))
    (hLowBit 1 (by decide)) (hBit 1) hDiv0 hStep0 hEq0
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hPhase1 := scalar_two_after_eleven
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
  have hPhase2 := scalar_four_after_zero_nine
    (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (hq.2.2.1 2 (hIndex 2 (by decide)))
    (hLowBit 3 (by decide)) (hBit 2) (hBit 3) (hLowBit 2 (by decide))
    hDiv2 hStep2 hEq2
  have hForm2 : q 2 = 4 + 9 * carry q 3 ∧ backCarry q N 2 = carry q 3 := by
    rcases hPhase2 with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
    · exact ⟨by simp only [hQ2,hLow3,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack2.trans hLow3.symm⟩
    · exact ⟨by simp only [hQ2,hLow3,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack2.trans hLow3.symm⟩
  have hInitial : ((q 1 = 0 ∧ q 2 = 4 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 13 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 13 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) := by
    rcases hPhase1 with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2High⟩
    · rcases hPhase2 with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
      · exact Or.inl ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩
      · exact Or.inr (Or.inl ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩)
    · rcases hPhase2 with ⟨_hQ2,_hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
      · exact False.elim (Nat.one_ne_zero (hBack2High.symm.trans hBack2))
      · exact Or.inr (Or.inr ⟨hQ1,hQ2,hLow2,hLow3,hBack1,hBack2⟩)
  have hDiv3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).1
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
  rw [h3,hForm2.1,hForm2.2] at hEq3
  have hPhase3 := scalar_seven_after_four_thirteen
    (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (hq.2.2.1 3 (hIndex 3 (by decide)))
    (hLowBit 4 (by decide)) (hBit 3) (hBit 4) (hLowBit 3 (by decide))
    hDiv3 hStep3 hEq3
  have hForm3 : q 3 = 3 + 9 * carry q 4 ∧ backCarry q N 3 = carry q 4 := by
    rcases hPhase3 with ⟨hQ3,hLow4,hBack3⟩ | ⟨hQ3,hLow4,hBack3⟩
    · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack3.trans hLow4.symm⟩
    · exact ⟨by simp only [hQ3,hLow4,Nat.mul_zero,Nat.mul_one,Nat.add_zero],
        hBack3.trans hLow4.symm⟩
  have hDiv4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).1
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  obtain ⟨hWindowLow,hWindowHigh⟩ := scalar_reflected_windows
    (q 4) (backCarry q N 4) (backCarry q N 5)
    (hq.2.2.1 4 (hIndex 4 (by decide))) (hBit 4) (hBit 5) hStep4
  have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
  rw [hForm3.1,hForm3.2] at hEq4
  have hTail := scalar_growing_low_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 4) (carry q 4)
    h4 (hq.2.2.1 4 (hIndex 4 (by decide)))
    (hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide))
    hDiv4 hWindowLow hWindowHigh hEq4
  exact ⟨hQ0,hLow1,hInitial,hPhase3,hTail,hBit 5⟩

theorem m_2247_low_n_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 2 ∧ nextColumns q N 1 = 2 ∧
      nextColumns q N 2 = 4 ∧ nextColumns q N 3 = 7 ∧
      (nextColumns q N 4 = 7 ∨ nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    (carry q N = 0 ∧ q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 3 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧
      backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 7 ∧ q 4 = 13 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 8 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1))) ∨
      (carry q N = 1 ∧ q 0 = 11 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 4 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 13 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 13 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      ((q 3 = 3 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
       (q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1)) ∧
      ((q 4 = nextColumns q N 4 - 3 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
       (q 4 = nextColumns q N 4 + 6 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1)) ∧
      backCarry q N 5 ≤ 1) := by
  by_cases hZero : carry q N = 0
  · exact Or.inl ⟨hZero,nongrowing_2247_ports q N hq hN hZero hWord⟩
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    exact Or.inr ⟨hGrow,growing_2247_ports q N hq hN hGrow hWord⟩

theorem m_2247_low_n_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (r m : Nat → Nat) (N K : Nat)
    (hr : Canonical (orbit n (t - 1)) r N)
    (hm : Canonical (orbit n t) m K) (hK : 5 ≤ K)
    (hWord : columnSum m K 0 = 2 ∧ columnSum m K 1 = 2 ∧
      columnSum m K 2 = 4 ∧ columnSum m K 3 = 7 ∧
      (columnSum m K 4 = 7 ∨ columnSum m K 4 = 8 ∨ columnSum m K 4 = 9)) :
    6 ≤ K ∧ 5 ≤ N ∧ nextWidth (columnSum r N) N = K ∧
      (∀ a, a < K → nextColumns (columnSum r N) N a = columnSum m K a) ∧
      ((carry (columnSum r N) N = 0 ∧ N = K ∧
        (columnSum r N) 0 = 1 ∧ (columnSum r N) 1 = 1 ∧ (columnSum r N) 2 = 2 ∧ (columnSum r N) 3 = 3 ∧
      carry (columnSum r N) 1 = 0 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧ carry (columnSum r N) 4 = 0 ∧
      backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0 ∧ backCarry (columnSum r N) N 3 = 0 ∧
      backCarry (columnSum r N) N 4 = 1 ∧
      ((columnSum m K 4 = 7 ∧ (columnSum r N) 4 = 13 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 8 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 0) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 9 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1))) ∨
       (carry (columnSum r N) N = 1 ∧ N + 1 = K ∧
        (columnSum r N) 0 = 11 ∧ carry (columnSum r N) 1 = 1 ∧
      (((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 4 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0) ∨
       ((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 1) ∨
       ((columnSum r N) 1 = 9 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 1 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 1 ∧ backCarry (columnSum r N) N 2 = 1)) ∧
      (((columnSum r N) 3 = 3 ∧ carry (columnSum r N) 4 = 0 ∧ backCarry (columnSum r N) N 3 = 0) ∨
       ((columnSum r N) 3 = 12 ∧ carry (columnSum r N) 4 = 1 ∧ backCarry (columnSum r N) N 3 = 1)) ∧
      (((columnSum r N) 4 = columnSum m K 4 - 3 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 4 = 0) ∨
       ((columnSum r N) 4 = columnSum m K 4 + 6 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 4 = 1)) ∧
      backCarry (columnSum r N) N 5 ≤ 1)) := by
  have _positiveSeed : 0 < n := hn
  have hmA : Admissible K (columnSum m K) :=
    NormalizationBridge.canonical_admissible (orbit n t) m K hm
  have hTailLower : 7 ≤ columnSum m K 4 := by
    rcases hWord.2.2.2.2 with h4 | h4 | h4 <;> rw [h4] <;> decide
  have hKNotFive : K ≠ 5 := by
    intro hFive
    have hSym : columnSum m K 0 = columnSum m K 4 := by
      simpa only [hFive] using hmA.2.2.2.1 0 hmA.1
    have hImpossible := hTailLower
    rw [← hSym,hWord.1] at hImpossible
    exact (by decide : ¬ (7 ≤ 2)) hImpossible
  have hK6 : 6 ≤ K := scalar_width_six K hK hKNotFive
  have hmNext : Canonical (orbit n ((t - 1) + 1)) m K := by
    rw [one_step_clock t ht]
    exact hm
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) r m N K hr hmNext
  have hrA : Admissible N (columnSum r N) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) r N hr
  have hN5 : 5 ≤ N := previous_width_lower (columnSum r N) N K 5 hK6 hWidth
  have hOutWord : nextColumns (columnSum r N) N 0 = 2 ∧ nextColumns (columnSum r N) N 1 = 2 ∧
      nextColumns (columnSum r N) N 2 = 4 ∧ nextColumns (columnSum r N) N 3 = 7 ∧
      (nextColumns (columnSum r N) N 4 = 7 ∨ nextColumns (columnSum r N) N 4 = 8 ∨ nextColumns (columnSum r N) N 4 = 9) := by
    rw [hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hK),
      hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hK),
      hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hK),
      hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hK),
      hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)]
    exact hWord
  have hPorts := m_2247_low_n_ports (columnSum r N) N hrA hN5 hOutWord
  rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts
  refine ⟨hK6,hN5,hWidth,hMap,?_⟩
  rcases hPorts with ⟨hZero,hProfile⟩ | ⟨hGrow,hProfile⟩
  · have hNK : N = K := by
      simpa only [nextWidth,hZero,if_pos] using hWidth
    exact Or.inl ⟨hZero,hNK,hProfile⟩
  · have hNK : N + 1 = K := by
      simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
    exact Or.inr ⟨hGrow,hNK,hProfile⟩

#print axioms m_2247_low_n_ports
#print axioms m_2247_low_n_parents
end P196.Direct196Nongrowth.M2247LowNParents

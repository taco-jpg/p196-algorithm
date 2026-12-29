import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing

/-!
SOURCE_ONLY_UNCOMPILED.
Exact nongrowing predecessor profiles for the eight assigned L prefixes.
The canonical theorem keeps the growing branch explicit and unconstrained
beyond its terminal carry, width relation, and the common full next map.
No inverse enumeration, rank premise, or occurrence assertion is used.
-/
namespace P196.Direct196Nongrowth.LFourFourEightNineFourteenParents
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

private theorem scalar_nine (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 9 + 10 * c = 2 * x + b) :
    x = 4 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_fourteen (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 14 + 10 * c = 2 * x + b) :
    x = 7 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_high_tails (y x c b : Nat)
    (hTail : y = 15 ∨ y = 17 ∨ y = 16)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : y + 10 * (c + 1) = 2 * x + b) :
    (y = 15 ∧ x = 17 ∧ c = 1 ∧ b = 1) ∨
    (y = 17 ∧ x = 18 ∧ c = 1 ∧ b = 1) ∨
    (y = 16 ∧ x = 18 ∧ c = 1 ∧ b = 0) := by
  have hCBits : c = 0 ∨ c = 1 := by omega
  have hBBits : b = 0 ∨ b = 1 := by omega
  rcases hTail with rfl | rfl | rfl <;>
    rcases hCBits with rfl | rfl <;>
    rcases hBBits with rfl | rfl <;> omega

private theorem scalar_low_tails (y x c b : Nat)
    (hTail : y = 14 ∨ y = 17 ∨ y = 16 ∨ y = 18)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : y + 10 * c = 2 * x + b) :
    (y = 14 ∧ x = 7 ∧ c = 0 ∧ b = 0) ∨
    (y = 17 ∧ x = 8 ∧ c = 0 ∧ b = 1) ∨
    (y = 16 ∧ x = 8 ∧ c = 0 ∧ b = 0) ∨
    (y = 18 ∧ x = 9 ∧ c = 0 ∧ b = 0) := by
  have hCBits : c = 0 ∨ c = 1 := by omega
  have hBBits : b = 0 ∨ b = 1 := by omega
  rcases hTail with rfl | rfl | rfl | rfl <;>
    rcases hCBits with rfl | rfl <;>
    rcases hBBits with rfl | rfl <;> omega

private theorem nongrowing_initial_columns (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) :
    q 0 = 2 ∧ q 1 = 2 ∧ q 2 = 4 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hDigit (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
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
    (hDigit 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1)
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
    (hDigit 1 (by decide)) (hLowBit 2 (by decide)) (hBit 2)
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
    (hDigit 2 (by decide)) (hLowBit 3 (by decide)) (hBit 3)
    hDiv2 hStep2 hEq2'
  exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3⟩

end P196.Direct196Nongrowth.LFourFourEightNineFourteenParents

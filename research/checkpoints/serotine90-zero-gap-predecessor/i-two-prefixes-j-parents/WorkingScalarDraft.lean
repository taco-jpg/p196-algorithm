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
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10) (hr : b = (x + z) / 10)
    (he : 15 + 10 * (c + 1) = x + 16 + 1 + b) :
    (x = 8 ∧ c = 0 ∧ b = 0) ∨ (x = 17 ∧ c = 1 ∧ b = 1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem scalar_fourteen_after_eight_phase (x c b z p : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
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

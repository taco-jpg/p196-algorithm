import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Necessary SAME canonical parents of G=[6,8,2,4,9].
The saved eleven-row projection is provenance only. No inverse, rank,
enumeration, model or occurrence assertion is imported or executed.
The supplied h/g witnesses and age-one boundary are retained.
One nongrowing case and ten growing cases are kept, with the final
reflected bit free in every growing case.
-/
namespace P196.Direct196Nongrowth.GSixEightTwoFourNineParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem fringe_fourth_low_zero (x c b : Nat)
    (hb : b≤1) (hc : c=x/10) (hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+b) :
    x=4 ∧ c=0 ∧ b=1 := by
  omega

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

private theorem f_rooms (N : Nat) (hN : 5 ≤ N) :
    1 < N ∧ 2 < N ∧ 3 < N ∧ 4 < N := by
  omega

private theorem f_clock (t : Nat) (ht : 1 ≤ t) :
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
    b = 0 ∨ b = 1 := by
  omega

private theorem g_short_width (K : Nat) (hK : 5 ≤ K) (hNot : ¬ 10 ≤ K) :
    K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 := by
  omega

private theorem g_width_ten (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 5 ≤ K)
    (h0 : q 0 = 6) (h1 : q 1 = 8) (h2 : q 2 = 2)
    (h3 : q 3 = 4) (h4 : q 4 = 9) : 10 ≤ K := by
  by_cases hTen : 10 ≤ K
  · exact hTen
  · rcases g_short_width K hK hTen with rfl | rfl | rfl | rfl | rfl
    · have hs := hq.2.2.2.1 0 (by decide : 0 < 5)
      change q 0 = q 4 at hs
      rw [h0,h4] at hs
      exact False.elim ((by decide : ¬ (6 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 1 (by decide : 1 < 6)
      change q 1 = q 4 at hs
      rw [h1,h4] at hs
      exact False.elim ((by decide : ¬ (8 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 2 (by decide : 2 < 7)
      change q 2 = q 4 at hs
      rw [h2,h4] at hs
      exact False.elim ((by decide : ¬ (2 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 3 (by decide : 3 < 8)
      change q 3 = q 4 at hs
      rw [h3,h4] at hs
      exact False.elim ((by decide : ¬ (4 : Nat) = 9) hs)
    · have he := hq.2.2.2.2 4 (by decide : 4 < 9) (by decide : 4 = 9-1-4)
      rw [h4] at he
      exact False.elim ((by decide : ¬ (9 : Nat) % 2 = 0) he)

private theorem ng_even_column (y x c b : Nat)
    (hEven : y % 2 = 0) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : y + 10*c = 2*x + b) :
    x = y/2 ∧ c = 0 ∧ b = 0 := by
  rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem growing_six_outer (x c b : Nat)
    (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hr : 1 = (x+b)/10) (he : 6+10*c=x+1) :
    x=15 ∧ c=1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;> omega

private theorem eight_after_fifteen (x c b z : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+1)/10) (hr : b=(x+z)/10)
    (he : 8+10*(c+1)=x+15+1+b) :
    (x=2 ∧ c=0 ∧ b=0) ∨ (x=11 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem two_after_eight (x c b z p : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+p)/10) (hr : b=(x+z)/10)
    (he : 2+10*(c+p)=x+(2+9*p)+p+b) :
    (x=0 ∧ c=0 ∧ b=0) ∨
      (p=1 ∧ x=9 ∧ c=1 ∧ b=1 ∧ z=1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
      rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem four_after_zero (x c b z : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=x/10) (hr : b=(x+z)/10)
    (he : 4+10*c=x+b) :
    (x=4 ∧ c=0 ∧ b=0) ∨ (x=13 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem four_after_nine (x c z : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+1)/10) (hr : 1=(x+z)/10)
    (he : 4+10*(c+1)=x+9+1+1) : x=13 ∧ c=1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;> omega

private theorem nine_after_four_or_thirteen (x c b z p : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+p)/10) (hr : b=(x+z)/10)
    (he : 9+10*(c+p)=x+(4+9*p)+p+b) :
    (x=5 ∧ c=0 ∧ b=0) ∨ (x=14 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

end P196.Direct196Nongrowth.GSixEightTwoFourNineParents

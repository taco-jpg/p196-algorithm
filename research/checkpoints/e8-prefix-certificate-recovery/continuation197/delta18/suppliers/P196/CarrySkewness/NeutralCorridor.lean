import P196.CarrySkewness.QuantitativeSkew

/-!
A mixed-type neutral corridor produces a quantified digit skew even
when the exact normalization gains a digit. This is an overflow-agnostic
local witness, not an assertion that the actual196 orbit preserves one.
-/
namespace P196.CarrySkewness

open DecimalDigits

/-- The two outgoing carry bits at an interior neutral column are set
by the nearest strict columns to its left and right, respectively.
The mirrored carry is the outgoing carry at the reflected old column;
the extra +1 in its index is essential. -/
theorem neutral_outgoing_bits
    (q c s : Nat → Nat) (L a b i : Nat)
    (hai : a < i) (hib : i < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9) (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j) :
    c (i+1) = (if q a < 9 then 0 else 1) ∧
      c (L-i) = (if q b < 9 then 0 else 1) := by
  have hi : i < L := by omega
  have hmi : mirror L i < L := by unfold mirror; omega
  have hmi1 : mirror L i+1 = L-i := by unfold mirror; omega
  have hqi := h i hai hib
  have hqmi : q (mirror L i) = 9 := (hs i hi).symm.trans hqi
  have hi_local := carry_local_type q c s i (hc i (by omega)) (hc (i+1) (by omega))
    (hd i hi) (he i hi)
  simp only [hqi, if_true] at hi_local
  have hm_local := carry_local_type q c s (mirror L i)
    (hc _ (by omega)) (hc _ (by omega)) (hd _ hmi) (he _ hmi)
  simp only [hqmi, if_true, hmi1] at hm_local
  have hca := carry_eq_trace q c s L hc0 hc hd he i (by omega)
  have hcb := carry_eq_trace q c s L hc0 hc hd he (mirror L i) (by omega)
  rw [hi_local, hm_local, hca, hcb]
  exact ⟨trace_nearest_strict q a i hai ha (fun j hj hj' => h j hj (by omega)),
    trace_nearest_reflected_strict q L b i hib hb hs hstrict (fun j hj hj' =>
      h j (by omega) hj')⟩

/-- Every *adjacent pair* of neutral columns in a mixed-type corridor
contributes precisely 18 to the doubled growing-step skew.
The single shifted-column loss is explicit. -/
theorem growth_cost_at_neutral_adjacency
    (q c s : Nat → Nat) (L a b i : Nat)
    (hai : a+1 < i) (hib : i < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    growthCost q c L i = 18 := by
  have hbits := neutral_outgoing_bits q c s L a b i (by omega) hib hb
    hs ha hstrict h hc0 hc hd he
  have hprev := neutral_outgoing_bits q c s L a b (i-1) (by omega) (by omega) hb
    hs ha hstrict h hc0 hc hd he
  have hqi := h i (by omega) hib
  have hqprev := h (i-1) (by omega) (by omega)
  have hi0 : i ≠ 0 := by omega
  unfold growthCost
  simp only [hi0, if_false, symResidual, carryImbalance, hqi, hqprev,
    hbits.1, hbits.2, hprev.1, hprev.2]
  by_cases hA : q a < 9 <;> by_cases hB : q b < 9
  · exact False.elim (htypes (by simp [hA, hB]))
  · simp [hA, hB]
  · simp [hA, hB]
  · exact False.elim (htypes (by simp [hA, hB]))

/-- Sum constant growth costs over an unbounded finite interval. -/
theorem growth_cost_constant_interval
    (q c : Nat → Nat) (L a n v : Nat)
    (h : ∀ j, a ≤ j → j < a+n → growthCost q c L j = v) :
    growthCostPrefix q c L (a+n) = growthCostPrefix q c L a + n*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpre := ih (fun j hj hj' => h j hj (by omega))
    change growthCostPrefix q c L (a+n) + growthCost q c L (a+n) =
      growthCostPrefix q c L a + (n+1)*v
    rw [hpre, h (a+n) (by omega) (by omega), Nat.add_mul, Nat.one_mul]
    omega

theorem growth_cost_prefix_mono (q c : Nat → Nat) (L a b : Nat) (hab : a ≤ b) :
    growthCostPrefix q c L a ≤ growthCostPrefix q c L b := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have hi := ih h
      simp only [growthCostPrefix]
      omega
    · have heq : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

/-- Exact contribution of the neutral-to-neutral adjacencies. -/
theorem growth_neutral_corridor_delta
    (q c s : Nat → Nat) (L a b : Nat)
    (hab : a+2 ≤ b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    growthCostPrefix q c L b =
      growthCostPrefix q c L (a+2) + 18*(b-(a+2)) := by
  have hh := growth_cost_constant_interval q c L (a+2) (b-(a+2)) 18 (by
    intro i hi hi'
    exact growth_cost_at_neutral_adjacency q c s L a b i (by omega)
      (by omega) hb hs ha hstrict h hc0 hc hd he htypes)
  have heq : a+2+(b-(a+2)) = b := by omega
  rw [heq, Nat.mul_comm (b-(a+2)) 18] at hh
  exact hh

/-- The exact lower bound persists under *either* actual width outcome.
The skew metric is doubled L1, so a mixed corridor of m neutral columns
always contributes at least 18*(m-1), without any finite-width cutoff. -/
theorem actual_mixed_corridor_cost_lower
    (d : Nat → Nat) (L a b : Nat)
    (hd : ∀ i, i < L → d i ≤ 9)
    (hab : a+2 ≤ b) (hb : b < L)
    (ha : columnSum d L a ≠ 9) (hstrict : columnSum d L b ≠ 9)
    (h : ∀ j, a < j → j < b → columnSum d L j = 9)
    (htypes : ¬ ((columnSum d L a < 9) ↔ (columnSum d L b < 9))) :
    18*(b-(a+2)) ≤ successorCost d L := by
  let q := columnSum d L
  have hsym : ∀ j, j < L → q j = q (mirror L j) := fun j hj =>
    columnSum_symmetric d L j hj
  by_cases hg : carry q L = 0
  · have hlow := neutral_corridor_lower q L a b (by omega) hb hsym ha hstrict h htypes
    change carry (columnSum d L) L = 0 at hg
    simp only [successorCost, hg, if_true]
    change 18*(b-(a+2)) ≤ 2*traceSkewPrefix q L L
    omega
  · have hdelta := growth_neutral_corridor_delta q (carry q) (output q) L a b
      hab hb hsym ha hstrict h rfl (carry_bounded _ L (columnSum_bounded d L hd))
      (fun i _ => output_bounded _ i) (fun i _ => column_equation _ i) htypes
    have hmono := growth_cost_prefix_mono q (carry q) L b L (by omega)
    change carry (columnSum d L) L ≠ 0 at hg
    simp only [successorCost, hg, if_false]
    change 18*(b-(a+2)) ≤ growthCostPrefix q (carry q) L L + growthCost q (carry q) L 0
    omega

/-- In particular, at least two neutral columns between opposite strict
types force a nonpalindromic next ordinary step irrespective of growth,
with an explicit quantitative certificate. -/
theorem actual_mixed_corridor_nonpalindrome
    (n : Nat) (d : Nat → Nat) (L a b : Nat)
    (hc : Canonical n d L) (hab : a+2 < b) (hb : b < L)
    (ha : columnSum d L a ≠ 9) (hstrict : columnSum d L b ≠ 9)
    (h : ∀ j, a < j → j < b → columnSum d L j = 9)
    (htypes : ¬ ((columnSum d L a < 9) ↔ (columnSum d L b < 9))) :
    ¬ Lychrel196.Palindrome (Lychrel196.step n) := by
  apply (actual_step_nonpalindrome_iff_successorCost_pos n d L hc).mpr
  have hlow := actual_mixed_corridor_cost_lower d L a b hc.2.1 (by omega)
    hb ha hstrict h htypes
  omega

#print axioms neutral_outgoing_bits
#print axioms growth_cost_at_neutral_adjacency
#print axioms growth_cost_constant_interval
#print axioms growth_cost_prefix_mono
#print axioms growth_neutral_corridor_delta
#print axioms actual_mixed_corridor_cost_lower
#print axioms actual_mixed_corridor_nonpalindrome

end P196.CarrySkewness

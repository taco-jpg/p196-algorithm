import P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement

/-! SOURCE_ONLY_UNCOMPILED.
Complete SAME-tuple k=3, E1 != 9 refinement.
The25 necessary head tuples do not assert reachability or exclude full words. -/
namespace Direct196Nongrowth.K3NotNineHeadRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Arithmetic lemmas below quantify only Nat values. Their tactic contexts
contain no column functions, orbit terms, carry definitions or profile records. -/
private theorem nat_predecessor_eq (L : Nat) (hL : 0 < L) :
    L = L - 1 + 1 := by
  dbg_trace "P196_HEAD_STAGE: nat_predecessor_eq"
  omega

private theorem nat_width_indices (L : Nat) (hL : 2 ≤ L) :
    0 < L ∧ 1 < L ∧ L - 1 + 1 = L ∧
      L - 1 - 1 = L - 2 ∧ L - 1 = L - 2 + 1 := by
  dbg_trace "P196_HEAD_STAGE: nat_width_indices"
  omega

private theorem nat_div_ten_zero_left (a b : Nat)
    (h : (a + b) / 10 = 0) : a / 10 = 0 := by
  dbg_trace "P196_HEAD_STAGE: nat_div_ten_zero_left"
  omega

private theorem nat_outer_small (x v y r s : Nat)
    (hv : v = 2 * x + r) (hy : y = 2 * v + s)
    (hy9 : y ≤ 9) : x ≤ 2 := by
  dbg_trace "P196_HEAD_STAGE: nat_outer_small"
  omega

private theorem nat_growing_outer_pair (a x h : Nat)
    (hh : h ≤ 1) (hg : (a + h) / 10 = 1)
    (hx : x + 10 * (a / 10) = a + 1) (hx2 : x ≤ 2) :
    (a = 10 ∧ x = 1) ∨ (a = 11 ∧ x = 2) := by
  dbg_trace "P196_HEAD_STAGE: nat_growing_outer_pair"
  omega

private theorem nat_outer_pair_data (a x : Nat)
    (hp : (a = 10 ∧ x = 1) ∨ (a = 11 ∧ x = 2)) :
    (a = 10 ∨ a = 11) ∧ x + 9 = a ∧ a / 10 = 1 := by
  dbg_trace "P196_HEAD_STAGE: nat_outer_pair_data"
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl rfl, rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl, rfl⟩

private theorem nat_actual_widths (k A W L : Nat)
    (hA : k + 11 ≤ 4 * A) (hWA : W = A) (hWL : L = W + 1) :
    2 ≤ W ∧ 3 ≤ L ∧ 0 < L ∧ 1 < L := by
  dbg_trace "P196_HEAD_STAGE: nat_actual_widths"
  omega

private theorem last_carry (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q L = (q 0 + carry q (L - 1)) / 10 := by
  dbg_trace "P196_HEAD_STAGE: last_carry:start"
  have he : L = L - 1 + 1 := nat_predecessor_eq L hL
  have ho : q 0 = q (L - 1) := by simpa only [Nat.sub_zero] using hs 0 hL
  calc
    carry q L = carry q (L - 1 + 1) := congrArg (carry q) he
    _ = (q (L - 1) + carry q (L - 1)) / 10 := rfl
    _ = (q 0 + carry q (L - 1)) / 10 := by rw [← ho]

#check last_carry

private theorem penultimate_carry (q : Nat → Nat) (L : Nat)
    (hL : 2 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
  dbg_trace "P196_HEAD_STAGE: penultimate_carry:start"
  obtain ⟨_, hL1, _, hi, he⟩ := nat_width_indices L hL
  have ho : q 1 = q (L - 2) := by simpa only [hi] using hs 1 hL1
  calc
    carry q (L - 1) = carry q (L - 2 + 1) := congrArg (carry q) he
    _ = (q (L - 2) + carry q (L - 2)) / 10 := rfl
    _ = (q 1 + carry q (L - 2)) / 10 := by rw [← ho]

#check penultimate_carry

/-- Physical scalar interface with opaque column functions.
Every premise is supplied from the SAME full leaf below. This declaration
keeps the nested profiled-run context and reducible orbit expressions out
of the arithmetic tactics; it adds no premise to the public endpoint. -/
private theorem physical_head_cases
    (W L : Nat) (G E Q : Nat → Nat) (y : Nat)
    (hW : 2 ≤ W) (hL : 3 ≤ L)
    (hGbound : ∀ i, i < W → G i ≤ 18)
    (hEbound : ∀ i, i < L → E i ≤ 18)
    (hQbound : ∀ i, i < L → Q i ≤ 18)
    (hGsym : ∀ i, i < W → G i = G (W - 1 - i))
    (hEsym : ∀ i, i < L → E i = E (L - 1 - i))
    (hQsym : ∀ i, i < L → Q i = Q (L - 1 - i))
    (hgrow : carry G W = 1)
    (hEzero : carry E L = 0)
    (hQzero : carry Q L = 0)
    (hEG0 : nextColumns G W 0 = E 0)
    (hEG1 : nextColumns G W 1 = E 1)
    (hEQ0 : nextColumns E L 0 = Q 0)
    (hEQ1 : nextColumns E L 1 = Q 1)
    (hQD0 : nextColumns Q L 0 = y)
    (hDlow : y ≤ 9)
    (hguard : DoubleLowGuard (E 1)
      (carry E 1 + carry E (L - 1 - 1))
      (carry Q 1 + carry Q (L - 1 - 1)))
    (hnine : E 1 ≠ 9) :
    HeadCases (G 0) (G 1) (E 0) (E 1) y := by
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:start"
  obtain ⟨hW0, hW1, hWlast, _, _⟩ := nat_width_indices W hW
  have hL2 : 2 ≤ L := Nat.le_trans (by decide : 2 ≤ 3) hL
  obtain ⟨hL0, hL1, _, hidx, _⟩ := nat_width_indices L hL2
  have hGlow : carry G 1 = G 0 / 10 := by simp only [carry, Nat.add_zero]
  have hElo : carry E 1 = E 0 / 10 := by simp only [carry, Nat.add_zero]
  have hQlo : carry Q 1 = Q 0 / 10 := by simp only [carry, Nat.add_zero]
  have hGh := carry_bounded G W hGbound (W - 1) (Nat.sub_le W 1)
  have hGt := last_carry G W hW0 hGsym
  have hEt := last_carry E L hL0 hEsym
  have hQt := last_carry Q L hL0 hQsym
  have hElo0 : carry E 1 = 0 :=
    hElo.trans (nat_div_ten_zero_left (E 0) (carry E (L - 1))
      (hEt.symm.trans hEzero))
  have hQlo0 : carry Q 1 = 0 :=
    hQlo.trans (nat_div_ten_zero_left (Q 0) (carry Q (L - 1))
      (hQt.symm.trans hQzero))
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:low_carries"
  have hEzero0 : carry E 0 = 0 := rfl
  have hQzero0 : carry Q 0 = 0 := rfl
  have hQ0 := next_column_no_overflow E L 0 hL0 hEsym hEzero
  rw [hEQ0] at hQ0
  change Q 0 + 10 * (carry E 1 + carry E (L - 0)) =
    2 * E 0 + carry E 0 + carry E (L - 1 - 0) at hQ0
  simp only [Nat.sub_zero, hElo0, hEzero, hEzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hQ0
  have hD0 := next_column_no_overflow Q L 0 hL0 hQsym hQzero
  rw [hQD0] at hD0
  change y + 10 * (carry Q 1 + carry Q (L - 0)) =
    2 * Q 0 + carry Q 0 + carry Q (L - 1 - 0) at hD0
  simp only [Nat.sub_zero, hQlo0, hQzero, hQzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hD0
  have hE0small : E 0 ≤ 2 :=
    nat_outer_small (E 0) (Q 0) y (carry E (L - 1))
      (carry Q (L - 1)) hQ0 hD0 hDlow
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:outer_linear"
  have hGouter := next_column_overflow_outer G W hW0 hgrow
  rw [hEG0, hGlow] at hGouter
  have houter : (G 0 = 10 ∧ E 0 = 1) ∨ (G 0 = 11 ∧ E 0 = 2) :=
    nat_growing_outer_pair (G 0) (E 0) (carry G (W - 1))
      hGh (hGt.symm.trans hgrow) hGouter hE0small
  obtain ⟨ha, hx, hGdiv⟩ := nat_outer_pair_data (G 0) (E 0) houter
  have hGlow1 : carry G 1 = 1 := hGlow.trans hGdiv
  have hG2 : carry G 2 = (G 1 + 1) / 10 := by
    change (G 1 + carry G 1) / 10 = _
    rw [hGlow1]
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:outer_classified"
  have hGpen := penultimate_carry G W hW hGsym
  have hEpen := penultimate_carry E L hL2 hEsym
  have hQpen := penultimate_carry Q L hL2 hQsym
  have hGinner := carry_bounded G W hGbound (W - 2) (Nat.sub_le W 2)
  have hEinner := carry_bounded E L hEbound (L - 2) (Nat.sub_le L 2)
  have hQinner := carry_bounded Q L hQbound (L - 2) (Nat.sub_le L 2)
  have hGin := next_column_overflow_interior G W 1 (by decide) hW1 hGsym hgrow
  simp only [hEG1, Nat.sub_self, hWlast, hG2, hgrow, hGlow1] at hGin
  have hQone := next_column_eq_image E L 1 hL1 hEsym hEzero
  rw [hEQ1] at hQone
  change Q 1 = image (E 1) (carry E 1) (carry E (L - 1 - 1)) at hQone
  simp only [hElo0, hidx, image, Nat.add_zero] at hQone
  change DoubleLowGuard (E 1)
    (carry E 1 + carry E (L - 1 - 1))
    (carry Q 1 + carry Q (L - 1 - 1)) at hguard
  simp only [hElo0, hQlo0, hidx, Nat.zero_add] at hguard
  have hQlinear : Q 0 = 2 * E 0 + (E 1 + carry E (L - 2)) / 10 := by
    simpa only [hEpen] using hQ0
  have hDlinear : y = 2 * Q 0 + (Q 1 + carry Q (L - 2)) / 10 := by
    simpa only [hQpen] using hD0
  have hz : E 1 + 10 * ((G 1 + 1) / 10 + 1) =
      G 1 + G 0 + 1 + (G 1 + carry G (W - 2)) / 10 := by
    simpa only [hGpen] using hGin
  have hz0 : (E 0 + (E 1 + carry E (L - 2)) / 10) / 10 = 0 := by
    simpa only [hEpen] using hEt.symm.trans hEzero
  have hv0 : (Q 0 + (Q 1 + carry Q (L - 2)) / 10) / 10 = 0 := by
    simpa only [hQpen] using hQt.symm.trans hQzero
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:scalar_premises"
  have hcase := scalar_head_cases (G 0) (G 1) (E 0) (E 1)
    (Q 0) (Q 1) y (carry G (W - 2)) (carry E (L - 2)) (carry Q (L - 2))
    ha (hGbound 1 hW1) hGinner hEinner hQinner hx
    hz hQlinear hQone hDlinear hz0 hv0 hDlow hguard hnine
  dbg_trace "P196_HEAD_STAGE: physical_head_cases:done"
  exact hcase

#check physical_head_cases


/-- Width facts are proved outside the nested full-profile context. -/
private theorem actual_leaf_widths
    (t L W : Nat) (g : Nat → Nat)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hWL : L = W + 1) :
    2 ≤ W ∧ 3 ≤ L ∧ 0 < L ∧ 1 < L := by
  dbg_trace "P196_HEAD_STAGE: actual_leaf_widths:start"
  obtain ⟨a, A, ha, hA, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 3)
  have hWA : W = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t - 3)) g a W A hg ha).1
  exact nat_actual_widths (t - 3) A W L hA hWA hWL

#check actual_leaf_widths

/-- Every premise of the full original leaf remains on this SAME tuple.
Every possible full witness receives one of25 joined head tuples.
No width cutoff, detached predecessor or E1=9 premise is added. -/
theorem full_leaf_head_cases
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) := by
  dbg_trace "P196_HEAD_STAGE: full_leaf_head_cases:start"
  have _common := And.intro ht (And.intro hcan (And.intro hfirst hpal))
  have _physical := And.intro hfinal hlater
  let G := columnSum g W
  let E := columnSum e L
  let Q := nextColumns E L
  let D := nextColumns Q L
  change carry G W = 1 at hgrow
  have hp := hfull.previous.original.entry.full.profiled
  have run := hp.run
  have hWL := hfull.previous.original.entry.incoming_width
  have hWL' : L = W + 1 := by
    first | exact hWL | exact hWL.symm
  obtain ⟨hW, hL, hL0, hL1⟩ := actual_leaf_widths t L W g hg hWL'
  dbg_trace "P196_HEAD_STAGE: full_leaf_head_cases:widths"
  have hGbound : ∀ i, i < W → G i ≤ 18 := columnSum_bounded g W hg.2.1
  have hEbound : ∀ i, i < L → E i ≤ 18 := columnSum_bounded e L run.start.2.1
  have hGsym : ∀ i, i < W → G i = G (W - 1 - i) := columnSum_symmetric g W
  have hEsym : ∀ i, i < L → E i = E (L - 1 - i) := columnSum_symmetric e L
  obtain ⟨hEzero, hQzero', _, _⟩ := run.literal_carries t L 3 d e
  change carry E L = 0 at hEzero
  have hQzero : carry Q L = 0 := hQzero' (by decide)
  have hQeq : Q = columnSum (output E) L := by
    funext i
    simp only [Q, nextColumns, hEzero, if_true]
  have hQbound : ∀ i, i < L → Q i ≤ 18 := by
    rw [hQeq]
    exact columnSum_bounded (output E) L (fun i _ => output_bounded E i)
  have hQsym : ∀ i, i < L → Q i = Q (L - 1 - i) := by
    rw [hQeq]
    exact columnSum_symmetric (output E) L
  dbg_trace "P196_HEAD_STAGE: full_leaf_head_cases:column_context"
  have hDcolumns : ∀ i, i < L → D i = columnSum d L i := by
    intro i hi
    simpa only [iterPairs, nextWidth,
      show carry (columnSum e L) L = 0 from hEzero, if_true] using run.final_columns i hi
  have hDlow : D 0 ≤ 9 := by
    rw [hDcolumns 0 hL0]
    exact hlow 0 hL0
  have hEG0 := hfull.previous.original.entry.incoming_columns 0 hL0
  have hEG1 := hfull.previous.original.entry.incoming_columns 1 hL1
  change nextColumns G W 0 = E 0 at hEG0
  change nextColumns G W 1 = E 1 at hEG1
  have hguard := (hp.three (by rfl) 1 hL1).1
  dbg_trace "P196_HEAD_STAGE: full_leaf_head_cases:physical_interface"
  have hcase := physical_head_cases W L G E Q (D 0) hW hL
    hGbound hEbound hQbound hGsym hEsym hQsym hgrow hEzero hQzero
    hEG0 hEG1 (by rfl) (by rfl) (by rfl) hDlow hguard hnine
  rw [hDcolumns 0 hL0] at hcase
  dbg_trace "P196_HEAD_STAGE: full_leaf_head_cases:done"
  exact hcase

#print axioms full_leaf_head_cases

end Direct196Nongrowth.K3NotNineHeadRefinement

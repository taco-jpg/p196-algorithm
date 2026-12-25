import P196.Direct196Nongrowth.OneNineClockFrontier

/-! SOURCE_ONLY_UNCOMPILED.
Complete SAME-tuple k=3, E1 != 9 refinement.
The25 necessary head tuples do not assert reachability or exclude full words. -/
namespace Direct196Nongrowth.K3NotNineHeadRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Five groups containing25 tuples (G0,G1,E0,E1,D0). -/
def HeadCases (a b x z y : Nat) : Prop :=
  (a = 10 ∧ x = 1 ∧
    ((y = 4 ∧
      ((b = 0 ∧ z = 1) ∨ ((b = 1 ∨ b = 10) ∧ z = 2) ∨
        (b = 9 ∧ (z = 0 ∨ z = 1)))) ∨
     (y = 5 ∧
      (((b = 3 ∨ b = 12) ∧ z = 4) ∨
       ((b = 4 ∨ b = 13) ∧ z = 5) ∨
       ((b = 5 ∨ b = 14) ∧ z = 6) ∨
       ((b = 6 ∨ b = 15) ∧ z = 7))) ∨
     (b = 18 ∧ z = 10 ∧ y = 6))) ∨
  (a = 11 ∧ x = 2 ∧
    ((y = 8 ∧
      ((b = 0 ∧ z = 2) ∨ (b = 9 ∧ (z = 1 ∨ z = 2)))) ∨
     (y = 9 ∧
      (((b = 2 ∨ b = 11) ∧ z = 4) ∨
       ((b = 3 ∨ b = 12) ∧ z = 5) ∨
       ((b = 4 ∨ b = 13) ∧ z = 6) ∨
       ((b = 5 ∨ b = 14) ∧ z = 7)))))

private theorem scalar_head_cases
    (a b x z v w y r s u : Nat)
    (ha : a = 10 ∨ a = 11) (hb : b ≤ 18)
    (hr : r ≤ 1) (hs : s ≤ 1) (hu : u ≤ 1)
    (hx : x + 9 = a)
    (hz : z + 10 * ((b + 1) / 10 + 1) = b + a + 1 + (b + r) / 10)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hz0 : (x + (z + s) / 10) / 10 = 0)
    (hv0 : (v + (w + u) / 10) / 10 = 0)
    (hy9 : y ≤ 9) (hg : DoubleLowGuard z s u) (hnine : z ≠ 9) :
    HeadCases a b x z y := by
  have hrCases : r = 0 ∨ r = 1 := by omega
  have hsCases : s = 0 ∨ s = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  unfold DoubleLowGuard at hg
  unfold HeadCases
  rcases ha with rfl | rfl <;>
    rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    omega

#check scalar_head_cases

private theorem last_carry (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q L = (q 0 + carry q (L - 1)) / 10 := by
  have he : L = L - 1 + 1 := by omega
  have ho : q 0 = q (L - 1) := by simpa only [Nat.sub_zero] using hs 0 hL
  calc
    carry q L = carry q (L - 1 + 1) := congrArg (carry q) he
    _ = (q (L - 1) + carry q (L - 1)) / 10 := rfl
    _ = (q 0 + carry q (L - 1)) / 10 := by rw [← ho]

#check last_carry

private theorem penultimate_carry (q : Nat → Nat) (L : Nat)
    (hL : 2 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
  have he : L - 1 = L - 2 + 1 := by omega
  have hi : L - 1 - 1 = L - 2 := by omega
  have ho : q 1 = q (L - 2) := by simpa only [hi] using hs 1 (by omega)
  calc
    carry q (L - 1) = carry q (L - 2 + 1) := congrArg (carry q) he
    _ = (q (L - 2) + carry q (L - 2)) / 10 := rfl
    _ = (q 1 + carry q (L - 2)) / 10 := by rw [← ho]

#check penultimate_carry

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
  have _common := And.intro ht (And.intro hcan (And.intro hfirst hpal))
  have _physical := And.intro hfinal hlater
  let G := columnSum g W
  let E := columnSum e L
  let Q := nextColumns E L
  let D := nextColumns Q L
  change carry G W = 1 at hgrow
  have hp := hfull.previous.original.entry.full.profiled
  have run := hp.run
  obtain ⟨a, A, ha, hA, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 3)
  have hWA : W = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t - 3)) g a W A hg ha).1
  have hW : 2 ≤ W := by omega
  have hWL := hfull.previous.original.entry.incoming_width
  have hL : 3 ≤ L := by omega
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
  have hDcolumns : ∀ i, i < L → D i = columnSum d L i := by
    intro i hi
    simpa only [iterPairs, nextWidth, hEzero, if_true] using run.final_columns i hi
  have hDlow : D 0 ≤ 9 := by
    rw [hDcolumns 0 (by omega)]
    exact hlow 0 (by omega)
  have hEG0 := hfull.previous.original.entry.incoming_columns 0 (by omega)
  have hEG1 := hfull.previous.original.entry.incoming_columns 1 (by omega)
  change nextColumns G W 0 = E 0 at hEG0
  change nextColumns G W 1 = E 1 at hEG1
  have hGlow : carry G 1 = G 0 / 10 := by simp only [carry, Nat.add_zero]
  have hElo : carry E 1 = E 0 / 10 := by simp only [carry, Nat.add_zero]
  have hQlo : carry Q 1 = Q 0 / 10 := by simp only [carry, Nat.add_zero]
  have hGh := carry_bounded G W hGbound (W - 1) (by omega)
  have hEh := carry_bounded E L hEbound (L - 1) (by omega)
  have hQh := carry_bounded Q L hQbound (L - 1) (by omega)
  have hGt := last_carry G W (by omega) hGsym
  have hEt := last_carry E L (by omega) hEsym
  have hQt := last_carry Q L (by omega) hQsym
  have hElo0 : carry E 1 = 0 := by omega
  have hQlo0 : carry Q 1 = 0 := by omega
  have hEzero0 : carry E 0 = 0 := rfl
  have hQzero0 : carry Q 0 = 0 := rfl
  have hQ0 := next_column_no_overflow E L 0 (by omega) hEsym hEzero
  change Q 0 + 10 * (carry E 1 + carry E (L - 0)) =
    2 * E 0 + carry E 0 + carry E (L - 1 - 0) at hQ0
  simp only [Nat.sub_zero, hElo0, hEzero, hEzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hQ0
  have hD0 := next_column_no_overflow Q L 0 (by omega) hQsym hQzero
  change D 0 + 10 * (carry Q 1 + carry Q (L - 0)) =
    2 * Q 0 + carry Q 0 + carry Q (L - 1 - 0) at hD0
  simp only [Nat.sub_zero, hQlo0, hQzero, hQzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hD0
  have hE0small : E 0 ≤ 2 := by omega
  have hQ0small : Q 0 ≤ 4 := by omega
  have hGouter := next_column_overflow_outer G W (by omega) hgrow
  rw [hEG0, hGlow] at hGouter
  have houter : (G 0 = 10 ∧ E 0 = 1) ∨ (G 0 = 11 ∧ E 0 = 2) := by
    have hb := hGbound 0 (by omega)
    omega
  have hGlow1 : carry G 1 = 1 := by omega
  have hG2 : carry G 2 = (G 1 + 1) / 10 := by
    change (G 1 + carry G 1) / 10 = _
    rw [hGlow1]
  have hGpen := penultimate_carry G W hW hGsym
  have hEpen := penultimate_carry E L (by omega) hEsym
  have hQpen := penultimate_carry Q L (by omega) hQsym
  have hGinner := carry_bounded G W hGbound (W - 2) (by omega)
  have hEinner := carry_bounded E L hEbound (L - 2) (by omega)
  have hQinner := carry_bounded Q L hQbound (L - 2) (by omega)
  have hGin := next_column_overflow_interior G W 1 (by decide) (by omega) hGsym hgrow
  have hWlast : W - 1 + 1 = W := by omega
  simp only [hEG1, Nat.sub_self, hWlast, hG2, hgrow, hGlow1] at hGin
  have hQone := next_column_eq_image E L 1 (by omega) hEsym hEzero
  change Q 1 = image (E 1) (carry E 1) (carry E (L - 1 - 1)) at hQone
  have hidx : L - 1 - 1 = L - 2 := by omega
  simp only [hElo0, hidx, image, Nat.add_zero] at hQone
  have hguard := (hp.three (by rfl) 1 (by omega)).1
  change DoubleLowGuard (E 1)
    (carry E 1 + carry E (L - 1 - 1))
    (carry Q 1 + carry Q (L - 1 - 1)) at hguard
  simp only [hElo0, hQlo0, hidx, Nat.zero_add] at hguard
  have hQlinear : Q 0 = 2 * E 0 + (E 1 + carry E (L - 2)) / 10 := by omega
  have hDlinear : D 0 = 2 * Q 0 + (Q 1 + carry Q (L - 2)) / 10 := by omega
  have hz : E 1 + 10 * ((G 1 + 1) / 10 + 1) =
      G 1 + G 0 + 1 + (G 1 + carry G (W - 2)) / 10 := by omega
  have hcase := scalar_head_cases (G 0) (G 1) (E 0) (E 1)
    (Q 0) (Q 1) (D 0) (carry G (W - 2)) (carry E (L - 2)) (carry Q (L - 2))
    (by omega) (hGbound 1 (by omega)) hGinner hEinner hQinner (by omega)
    hz hQlinear hQone hDlinear (by omega) (by omega) hDlow hguard hnine
  rw [hDcolumns 0 (by omega)] at hcase
  exact hcase

#print axioms full_leaf_head_cases

end Direct196Nongrowth.K3NotNineHeadRefinement

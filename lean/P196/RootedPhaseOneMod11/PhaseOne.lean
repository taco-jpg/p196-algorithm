import P196.LatticeBand.Cert
import P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge

/-!
# Exact phase-one modulo-11 filters for two rooted edge templates

Applications of the existing `Agent2Exterior.normalize_alternating_mod11`
congruence 和 `LatticeBand.pairs_tm` to two specified width-64 edges.
The sole dynamical premise is acceptance by the existing `ledgeOK` checker.
The endpoints prove necessary residues for the output prefix; no accepted
edge, closed cycle, SAT-to-checker bridge, or decimal Lychrel witness is asserted.
-/
namespace RootedPhaseOneMod11

open Agent120.Neutral Agent2Exterior LatticeBand

def r6 : List Nat := [18, 12, 6, 6, 12, 18]
def r6Next : List Nat := [18, 12, 9, 12, 9, 12]
def v3 : List Nat := [10, 10, 4]
def v3Next : List Nat := [5, 2, 5]

private theorem normalize_eq_norm (P : List Nat) (e : Nat) :
    Agent2Exterior.normalize P e = norm 10 P e := by
  induction P generalizing e with
  | nil => rfl
  | cons p ps ih => simp only [Agent2Exterior.normalize, norm, ih]

/-- Reuse the existing normalization congruence, including its appended
final carry; the output is the genuine canonical digit list. -/
private theorem normalized_pairs_zero (P : List Nat)
    (hP : alternatingSum P % 11 = 0) (hg : (norm 10 P 0).2 = 1) :
    alternatingSum (pairs (digits 10 (val 10 P))) % 11 = 0 := by
  let D := (norm 10 P 0).1
  have hn : norm 10 P 0 = (D, 1) := by
    rw [← hg]
  have hd := digits_of_norm 10 (by decide) P D 1 hn (by decide)
    (by intro h; contradiction)
  simp only [Nat.one_ne_zero, if_false] at hd
  have hm := normalize_alternating_mod11 P 0
  rw [normalize_eq_norm P 0, hn] at hm
  simp only [Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.add_zero, hP] at hm
  have hlen : D.length = P.length := norm_length 10 P 0
  have hz : alternatingSum (D ++ [1]) % 11 = 0 := by
    rw [alternatingSum_append, hlen]
    simpa only [alternatingSum, Int.natCast_one, Int.sub_zero, Int.mul_one] using hm
  rw [hd]
  unfold pairs
  rw [alternatingSum_zip_add _ _ (by simp), alternatingSum_reverse]
  rcases paritySign_cases (D ++ [1]).length with hs | hs <;>
    simp only [hs, Int.one_mul, Int.neg_one_mul, Int.neg_neg] <;> omega

/-- Only extraction of the final carry is needed from the already proved
absorbing-block normalizer. -/
private theorem tm_norm_carry {B W : List Nat} {cs : Nat}
    (h : LHyp 10 B W cs) (q rho : Nat) (hrho : rho < W.length) :
    (norm 10 (tm B W (W.length * (q + 1) + rho)) 0).2 = gm 10 B W rho cs := by
  have habs : (norm 10 W (e1 10 B)).2 = cs := by
    rcases (by have := h.e1_le; omega : e1 10 B = 0 ∨ e1 10 B = 1) with he | he
    · rw [he]; exact h.abs0
    · rw [he]; exact h.abs1
  have hfix : (norm 10 W cs).2 = cs := by
    rcases (by have := h.cs_le; omega : cs = 0 ∨ cs = 1) with he | he
    · rw [he]; exact h.abs0.trans he
    · rw [he]; exact h.abs1.trans he
  unfold tm
  rw [band_eq_rp W h.wne (q + 1) rho hrho]
  simp only [norm_append]
  rw [show (norm 10 B 0).2 = e1 10 B from rfl,
    norm_rp_absorb habs hfix q]
  rfl

theorem r6_phase_one (B0 B1 : List Nat)
    (hB0 : B0.length = 64) (hB1 : B1.length = 64)
    (hOK : ledgeOK 10 ⟨B0, r6, 0, B1, r6Next⟩ = true) :
    alternatingSum B1 % 11 = 2 := by
  obtain ⟨hyp, hrho, hH, hG, _, _⟩ := ledgeOK_sound hOK
  change LHyp 10 B0 r6 1 at hyp
  change Hh (Lw 10 B0 r6) (Rw 10 B0 r6 0 1) (Yb 10 r6 1) = B1 ++ r6Next at hH
  change gen (Yb 10 r6 1) (dd 10 B0 r6 0 1) = r6Next at hG
  have hg : gm 10 B0 r6 0 1 = 1 := by
    have hb := hyp.gm_le 0
    by_cases hz : gm 10 B0 r6 0 1 = 0
    · have hd : dd 10 B0 r6 0 1 = 6 := by unfold dd; rw [hz]; rfl
      rw [hd] at hG
      exact False.elim ((by decide : gen (Yb 10 r6 1) 6 ≠ r6Next) hG)
    · omega
  have hP : alternatingSum (tm B0 r6 12) % 11 = 0 := by
    have hc : alternatingSum (band r6 12) = 0 := by decide
    have hl : (band r6 12).length = 12 := by decide
    rw [tm, alternatingSum_append, alternatingSum_append, alternatingSum_reverse,
      hB0, hc, hl]
    simp [paritySign] <;> omega
  have hn : (norm 10 (tm B0 r6 12) 0).2 = 1 := by
    have hh := tm_norm_carry hyp 1 0 (by decide)
    simpa only [r6, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul, Nat.add_zero] using hh.trans hg
  have hz := normalized_pairs_zero (tm B0 r6 12) hP hn
  have hp := pairs_tm hyp 1 0 (by decide) (by decide)
  have hd : dd 10 B0 r6 0 1 = 5 := by unfold dd; rw [hg]; rfl
  rw [hH, hG, hd] at hp
  change pairs (digits 10 (val 10 (tm B0 r6 12))) =
    (B1 ++ r6Next) ++ (band r6Next 1 ++ (B1 ++ r6Next).reverse) at hp
  rw [hp] at hz
  simp only [alternatingSum_append, alternatingSum_reverse, List.length_append, hB1] at hz
  simp only [r6Next, band, rp, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMod, List.take_succ_cons, List.take_zero,
    List.nil_append, alternatingSum, paritySign] at hz
  omega

theorem v3_phase_one (B0 B1 : List Nat)
    (hB0 : B0.length = 64) (hB1 : B1.length = 64)
    (hOK : ledgeOK 10 ⟨B0, v3, 2, B1, v3Next⟩ = true) :
    alternatingSum B1 % 11 = 7 := by
  obtain ⟨hyp, hrho, hH, hG, _, _⟩ := ledgeOK_sound hOK
  change LHyp 10 B0 v3 0 at hyp
  change Hh (Lw 10 B0 v3) (Rw 10 B0 v3 2 0) (Yb 10 v3 0) = B1 ++ v3Next at hH
  change gen (Yb 10 v3 0) (dd 10 B0 v3 2 0) = v3Next at hG
  have hg : gm 10 B0 v3 2 0 = 1 := by
    have hb := hyp.gm_le 2
    by_cases hz : gm 10 B0 v3 2 0 = 0
    · have hd : dd 10 B0 v3 2 0 = 1 := by unfold dd; rw [hz]; rfl
      rw [hd] at hG
      exact False.elim ((by decide : gen (Yb 10 v3 0) 1 ≠ v3Next) hG)
    · omega
  have hP : alternatingSum (tm B0 v3 8) % 11 = 0 := by
    have hc : alternatingSum (band v3 8) = 0 := by decide
    have hl : (band v3 8).length = 8 := by decide
    rw [tm, alternatingSum_append, alternatingSum_append, alternatingSum_reverse,
      hB0, hc, hl]
    simp [paritySign] <;> omega
  have hn : (norm 10 (tm B0 v3 8) 0).2 = 1 := by
    have hh := tm_norm_carry hyp 1 2 (by decide)
    simpa only [v3, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMul] using hh.trans hg
  have hz := normalized_pairs_zero (tm B0 v3 8) hP hn
  have hp := pairs_tm hyp 1 2 (by decide) (by decide)
  have hd : dd 10 B0 v3 2 0 = 0 := by unfold dd; rw [hg]; rfl
  rw [hH, hG, hd] at hp
  change pairs (digits 10 (val 10 (tm B0 v3 8))) =
    (B1 ++ v3Next) ++ (band v3Next 3 ++ (B1 ++ v3Next).reverse) at hp
  rw [hp] at hz
  simp only [alternatingSum_append, alternatingSum_reverse, List.length_append, hB1] at hz
  simp only [v3Next, band, rp, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMod, List.take_succ_cons, List.take_zero,
    List.nil_append, List.append_nil, alternatingSum, paritySign] at hz
  omega

#print axioms r6_phase_one
#print axioms v3_phase_one

end RootedPhaseOneMod11

import P196.Foundations.IncomingCarry

/-!
An actual growth step that emits a neutral-nine strip forces alternating
source residues. All carry equalities refer to the SAME finite word.
This checkpoint contains completed local helpers; the two public interval
and even-centre endpoints are being assembled separately.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The residue at the seed index is r; each emitted nine flips it to 9-r. -/
def growthStripResidue (r u i : Nat) : Nat :=
  if (i-(u-1))%2 = 0 then r else 9-r

private theorem reset_at_non_nine
    (g : Nat → Nat) (W i : Nat) (ha : Admissible W g)
    (hi : i < W) (hne : g i ≠ 9) :
    carry g (i+1) = carry g (W-i) := by
  have ht := folded_carry_transition g W i hi ha.2.2.2.1
  have hb0 := carry_bounded g W ha.2.2.1 i (Nat.le_of_lt hi)
  have hb1 := carry_bounded g W ha.2.2.1 (W-1-i)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  have heq : (g i+carry g i)/10 = (g i+carry g (W-1-i))/10 := by
    by_cases hsame : (g i+carry g i)/10 = (g i+carry g (W-1-i))/10
    · exact hsame
    · exact False.elim (hne
        ((IncomingCarry.column_transfer_ne_iff (g i) (carry g i)
          (carry g (W-1-i)) (ha.2.2.1 i hi) hb0 hb1).mp hsame).2)
  exact ht.1.trans (heq.trans ht.2.symm)

private theorem neutral_emission_reduce (a B p b t : Nat)
    (h : 9+10*(t+p) = B+(a+9*p)+p+b) :
    B+a+b = 9+10*t := by
  omega

private theorem neutral_source_not_nine (a B b t : Nat)
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hb : b ≤ 1)
    (h : B+a+b = 9+10*t) : B ≠ 9 := by
  omega

private theorem neutral_source_residue (a B b t : Nat)
    (ha8 : a ≤ 8) (hreset : t = b)
    (h : B+a+b = 9+10*t) : B = (9-a)+9*t := by
  omega

private theorem successor_cut (W i : Nat) (hi : i+1 < W) :
    W-(i+1)+1 = W-i := by
  omega

private theorem growth_nine_step
    (g : Nat → Nat) (W i a : Nat) (ha : Admissible W g)
    (hi : i+1 < W) (hc : carry g W = 1)
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8)
    (hprev : g i = a+9*carry g (i+1))
    (hmatch : carry g (i+1) = carry g (W-i))
    (h9 : nextColumns g W (i+1) = 9) :
    g (i+1) = (9-a)+9*carry g (i+1+1) ∧
      carry g (i+1+1) = carry g (W-(i+1)) := by
  have hcut := successor_cut W i hi
  have he := next_column_overflow_interior g W (i+1)
    (Nat.succ_pos i) hi ha.2.2.2.1 hc
  rw [h9, Nat.add_sub_cancel, hcut, ← hmatch, hprev] at he
  have hlinear := neutral_emission_reduce a (g (i+1)) (carry g (i+1))
    (carry g (W-(i+1))) (carry g (i+1+1)) he
  have hb := carry_bounded g W ha.2.2.1 (W-(i+1)) (Nat.sub_le _ _)
  have hne := neutral_source_not_nine a (g (i+1))
    (carry g (W-(i+1))) (carry g (i+1+1)) ha0 ha8 hb hlinear
  have hreset := reset_at_non_nine g W (i+1) ha hi hne
  exact ⟨neutral_source_residue a (g (i+1)) (carry g (W-(i+1)))
    (carry g (i+1+1)) ha8 hreset hlinear, hreset⟩

private theorem seed_quotient (r c : Nat)
    (hr : r = 2 ∨ r = 3) (hc : c ≤ 1) : (r+9+c)/10 = 1 := by
  rcases hr with hr | hr <;> omega

private theorem growth_seed
    (g : Nat → Nat) (W i r : Nat) (ha : Admissible W g)
    (hi : i < W) (hr : r = 2 ∨ r = 3) (hseed : g i = r+9) :
    g i = r+9*carry g (i+1) ∧
      carry g (i+1) = carry g (W-i) := by
  have ht := folded_carry_transition g W i hi ha.2.2.2.1
  have hb0 := carry_bounded g W ha.2.2.1 i (Nat.le_of_lt hi)
  have hb1 := carry_bounded g W ha.2.2.1 (W-1-i)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hlo : carry g (i+1) = 1 := by
    rw [ht.1, hseed]
    exact seed_quotient r (carry g i) hr hb0
  have hhi : carry g (W-i) = 1 := by
    rw [ht.2, hseed]
    exact seed_quotient r (carry g (W-1-i)) hr hb1
  refine ⟨?_, hlo.trans hhi.symm⟩
  simpa only [hlo, Nat.mul_one] using hseed

private theorem alternating_bounds (r d : Nat) (hr : r = 2 ∨ r = 3) :
    1 ≤ (if d%2 = 0 then r else 9-r) ∧
      (if d%2 = 0 then r else 9-r) ≤ 8 := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd]
    rcases hr with hr | hr <;> omega
  · simp only [if_neg hd]
    rcases hr with hr | hr <;> omega

private theorem alternating_flip (r d : Nat) (hr : r = 2 ∨ r = 3) :
    9-(if d%2 = 0 then r else 9-r) =
      (if (d+1)%2 = 0 then r else 9-r) := by
  have hr9 : r ≤ 9 := by omega
  by_cases hd : d%2 = 0
  · have hn : (d+1)%2 ≠ 0 := by omega
    simp only [if_pos hd, if_neg hn]
  · have hn : (d+1)%2 = 0 := by omega
    simp only [if_neg hd, if_pos hn] <;> omega

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip

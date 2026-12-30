import P196.CarrySkewness.NeutralCorridor

/-! Boundary-corrected growing skew of a mixed-type neutral corridor.
Unlike the interior-only bound, this detects most single-neutral corridors.
-/
namespace P196.CarrySkewness

open DecimalDigits

/-- For a strict source column, both reflected outgoing carries are
determined solely by its reset type. -/
theorem strict_outgoing_bits
    (q c s : Nat → Nat) (L i : Nat) (hi : i < L)
    (hq : ∀ j, j < L → q j = q (mirror L j)) (hn : q i ≠ 9)
    (hb : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    c (i+1) = (if q i < 9 then 0 else 1) ∧
      c (L-i) = (if q i < 9 then 0 else 1) := by
  let j := mirror L i
  have hj : j < L := by dsimp [j, mirror]; omega
  have hj1 : j+1 = L-i := by dsimp [j, mirror]; omega
  have hqij : q i = q j := hq i hi
  have hci := carry_local_type q c s i (hb i (by omega)) (hb (i+1) (by omega))
    (hd i hi) (he i hi)
  have hcj := carry_local_type q c s j (hb j (by omega)) (hb (j+1) (by omega))
    (hd j hj) (he j hj)
  rw [← hqij, hj1] at hcj
  simp only [hn, if_false] at hci hcj
  exact ⟨hci, hcj⟩

/-- Additional doubled L1 cost at a strict-to-neutral interface. -/
def edgeCost (v : Nat) : Nat := if v < 9 then 2*(8-v) else 2*(v-10)

/-- First neutral column of a mixed corridor: the exact cost is
twice the deviation of its preceding strict coefficient from the
nearest neutral-adjacent reset value (8 or 10). -/
theorem growth_corridor_left_edge
    (q c s : Nat → Nat) (L a b : Nat)
    (hab : a+1 < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    growthCost q c L (a+1) = edgeCost (q a) := by
  have hA := strict_outgoing_bits q c s L a (by omega) hs ha hc hd he
  have hI := neutral_outgoing_bits q c s L a b (a+1) (by omega) hab hb
    hs ha hstrict h hc0 hc hd he
  have hi := h (a+1) (by omega) hab
  have hzero : a+1 ≠ 0 := by omega
  unfold growthCost
  simp only [hzero, if_false, Nat.add_sub_cancel, symResidual, carryImbalance,
    hi, hA.1, hA.2, hI.1, hI.2]
  unfold edgeCost
  by_cases hltA : q a < 9
  · have hltB : ¬ q b < 9 := fun hB => htypes (by simp [hltA,hB])
    simp only [hltA, hltB, if_true, if_false]
    rw [Int.natAbs_eq_iff]
    left
    omega
  · have hltB : q b < 9 := by
      apply Classical.byContradiction
      intro hB
      exact htypes (by simp [hltA,hB])
    simp only [hltA, hltB, if_true, if_false]
    rw [Int.natAbs_eq_iff]
    right
    omega

/-- Right strict column of a mixed corridor has its own exact edge
cost. These boundary terms vanish only for reset values 8 and 10. -/
theorem growth_corridor_right_edge
    (q c s : Nat → Nat) (L a b : Nat)
    (hab : a+1 < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    growthCost q c L b = edgeCost (q b) := by
  have hB := strict_outgoing_bits q c s L b hb hs hstrict hc hd he
  have hI := neutral_outgoing_bits q c s L a b (b-1) (by omega) (by omega) hb
    hs ha hstrict h hc0 hc hd he
  have hi := h (b-1) (by omega) (by omega)
  have hzero : b ≠ 0 := by omega
  unfold growthCost
  simp only [hzero, if_false, symResidual, carryImbalance,
    hi, hB.1, hB.2, hI.1, hI.2]
  unfold edgeCost
  by_cases hltA : q a < 9
  · have hltB : ¬ q b < 9 := fun hh => htypes (by simp [hltA,hh])
    simp only [hltA, hltB, if_true, if_false]
    rw [Int.natAbs_eq_iff]
    left
    omega
  · have hltB : q b < 9 := by
      apply Classical.byContradiction
      intro hh
      exact htypes (by simp [hltA,hh])
    simp only [hltA, hltB, if_true, if_false]
    rw [Int.natAbs_eq_iff]
    right
    omega

/-- Complete exact contribution from the first neutral column through
the right strict column, counting both edges. In the degenerate case
of one neutral column, exactly the 8,9,10 ordered corridor (or its
reverse) has zero local growing skew. -/
theorem growth_corridor_full_delta
    (q c s : Nat → Nat) (L a b : Nat)
    (hab : a+1 < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (hc0 : c 0 = 0) (hc : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j+10*c (j+1)=q j+c j)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    growthCostPrefix q c L (b+1) =
      growthCostPrefix q c L (a+1) + edgeCost (q a) +
      18*(b-(a+2)) + edgeCost (q b) := by
  have hmid := growth_neutral_corridor_delta q c s L a b (by omega) hb
    hs ha hstrict h hc0 hc hd he htypes
  have hleft := growth_corridor_left_edge q c s L a b hab hb hs ha hstrict h
    hc0 hc hd he htypes
  have hright := growth_corridor_right_edge q c s L a b hab hb hs ha hstrict h
    hc0 hc hd he htypes
  change growthCostPrefix q c L b + growthCost q c L b = _
  rw [hmid, hright]
  change growthCostPrefix q c L (a+1) + growthCost q c L (a+1) +
    18*(b-(a+2)) + edgeCost (q b) = _
  rw [hleft]

/-- For any actual width choice, the mixed-type corridor contributes
at least 18 per adjacent neutral pair plus a clipped exact edge cost.
This covers the single-neutral case except the sharp 8,9,10 local
degeneracy. -/
theorem actual_mixed_corridor_boundary_lower
    (d : Nat → Nat) (L a b : Nat)
    (hd : ∀ i, i < L → d i ≤ 9)
    (hab : a+1 < b) (hb : b < L)
    (ha : columnSum d L a ≠ 9) (hstrict : columnSum d L b ≠ 9)
    (h : ∀ j, a < j → j < b → columnSum d L j = 9)
    (htypes : ¬ ((columnSum d L a < 9) ↔ (columnSum d L b < 9))) :
    18*(b-(a+2)) + min 18 (edgeCost (columnSum d L a) + edgeCost (columnSum d L b))
       ≤ successorCost d L := by
  let q := columnSum d L
  have hsym : ∀ j, j < L → q j = q (mirror L j) := fun j hj =>
    columnSum_symmetric d L j hj
  by_cases hg : carry q L = 0
  · have hlow := neutral_corridor_lower q L a b (by omega) hb hsym ha hstrict h htypes
    have hm : min 18 (edgeCost (q a)+edgeCost (q b)) ≤ 18 := Nat.min_le_left _ _
    change carry (columnSum d L) L = 0 at hg
    simp only [successorCost, hg, if_true]
    change 18*(b-(a+2)) + min 18 (edgeCost (q a)+edgeCost (q b)) ≤
      2*traceSkewPrefix q L L
    omega
  · have hdelta := growth_corridor_full_delta q (carry q) (output q) L a b
      hab hb hsym ha hstrict h rfl (carry_bounded _ L (columnSum_bounded d L hd))
      (fun i _ => output_bounded _ i) (fun i _ => column_equation _ i) htypes
    have hmono := growth_cost_prefix_mono q (carry q) L (b+1) L (by omega)
    have hm : min 18 (edgeCost (q a)+edgeCost (q b)) ≤ edgeCost (q a)+edgeCost (q b) :=
      Nat.min_le_right _ _
    change carry (columnSum d L) L ≠ 0 at hg
    simp only [successorCost, hg, if_false]
    change 18*(b-(a+2)) + min 18 (edgeCost (q a)+edgeCost (q b)) ≤
      growthCostPrefix q (carry q) L L + growthCost q (carry q) L 0
    omega

#print axioms strict_outgoing_bits
#print axioms growth_corridor_left_edge
#print axioms growth_corridor_right_edge
#print axioms growth_corridor_full_delta
#print axioms actual_mixed_corridor_boundary_lower

end P196.CarrySkewness

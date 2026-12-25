import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl

/-!
One fixed central-eleven growth collision. The two new literal edges are
width29 -> width30 -> the existing width31 control row. Every later edge
is reused from the accepted complete Control theorem.
The complete successor functions agree, including their nonzero tails.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthCollision

open DecimalDigits FoldedDecimal
open _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl
  (controlRow even_source_boundary_control)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def growthPredecessorRow (i : Nat) : Nat :=
  (#[18, 0, 9, 9, 9, 9, 9, 9, 14, 3, 4, 1, 8, 5, 6, 5, 8, 1, 4, 3, 14, 9, 9, 9, 9, 9, 9, 0, 18] : Array Nat).getD i 0

def collisionRow (i : Nat) : Nat :=
  (#[9, 9, 10, 9, 9, 9, 9, 9, 4, 8, 7, 5, 9, 13, 11, 11, 13, 9, 5, 7, 8, 4, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0

private theorem predecessor_finite :
    ∀ i : Fin 29,
      growthPredecessorRow i ≤ 18 ∧
      growthPredecessorRow i = growthPredecessorRow (29-1-i.val) ∧
      (i.val = 29-1-i.val → growthPredecessorRow i % 2 = 0) := by
  decide

private theorem collision_finite :
    ∀ i : Fin 30,
      collisionRow i ≤ 18 ∧
      collisionRow i = collisionRow (30-1-i.val) ∧
      (i.val = 30-1-i.val → collisionRow i % 2 = 0) := by
  decide

private theorem predecessor_admissible :
    Admissible 29 growthPredecessorRow := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (predecessor_finite ⟨i, hi⟩).1
  · intro i hi
    exact (predecessor_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (predecessor_finite ⟨i, hi⟩).2.2 hcentre

private theorem collision_admissible : Admissible 30 collisionRow := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (collision_finite ⟨i, hi⟩).1
  · intro i hi
    exact (collision_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (collision_finite ⟨i, hi⟩).2.2 hcentre

/- Only these two new physical edges are evaluated. -/
set_option synthInstance.maxSize 4096 in
private theorem checked_predecessor_edge :
    carry growthPredecessorRow 29 = 1 ∧
    nextWidth growthPredecessorRow 29 = 30 ∧
    (∀ i : Fin 30,
      nextColumns growthPredecessorRow 29 i.val = collisionRow i.val) := by
  decide

set_option synthInstance.maxSize 4096 in
private theorem checked_collision_edge :
    carry collisionRow 30 = 1 ∧
    nextWidth collisionRow 30 = 31 ∧
    (∀ i : Fin 31,
      nextColumns collisionRow 30 i.val = controlRow 1 i.val) := by
  decide

private theorem checked_source_facts :
    (collisionRow 0 = 9 ∧ collisionRow 1 = 9 ∧ collisionRow 2 = 10 ∧
      collisionRow 3 = 9 ∧ collisionRow 4 = 9 ∧ collisionRow 5 = 9 ∧
      collisionRow 6 = 9 ∧ collisionRow 7 = 9 ∧ collisionRow 8 = 4 ∧
      collisionRow 9 = 8 ∧ collisionRow 10 = 7) ∧
    (∀ i : Fin 8, 4 ≤ i.val → collisionRow i = 9) ∧
    collisionRow 14 = 11 ∧ collisionRow 15 = 11 := by
  decide

private theorem checked_values :
    DecimalDigits.value growthPredecessorRow 29 =
      181000000434185658144499999918 ∧
    DecimalDigits.value collisionRow 30 =
      1000999994876042239578500000099 := by
  decide

private theorem checked_residues :
    (DecimalDigits.value growthPredecessorRow 29 =
        181000000434185658144499999918 ∧
      DecimalDigits.value growthPredecessorRow 29 % 9 = 4) ∧
    (DecimalDigits.value collisionRow 30 =
        1000999994876042239578500000099 ∧
      DecimalDigits.value collisionRow 30 % 9 = 8 ∧
      ¬ 3 ∣ DecimalDigits.value collisionRow 30 ∧
      DecimalDigits.value collisionRow 30 % 11 = 0) := by
  rw [checked_values.1, checked_values.2] <;> decide

/- Beyond the physical width, extended retains the terminal carry.
Reflection uses natural-number subtraction, so the successor tail is 10. -/
private theorem growing_successor_tail
    (r : Nat → Nat) (hc : carry r 30 = 1) (hzero : r 0 = 9)
    (i : Nat) (hi : 31 ≤ i) :
    nextColumns r 30 i = 10 := by
  have hi30 : ¬ i < 30 := by omega
  have href : 30+1-1-i = 0 := by omega
  have hlarge : extended r 30 i = 1 := by
    simp only [extended, hi30, if_false, hc]
  have hsmall : extended r 30 0 = 9 := by
    change (r 0 + 0) % 10 = 9
    rw [hzero]
  simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, columnSum,
    reflected, href, hlarge, hsmall] using (rfl : (1 : Nat) + 9 = 10)

/-- The central-eleven word has an admissible width29 growth predecessor
and exactly the existing control's entire successor function. Its own
two-growth, three-nongrowth history and complete final bound therefore
come directly from the accepted Control theorem. -/
theorem central_eleven_growth_collision_control :
    let p := growthPredecessorRow
    let q := collisionRow
    let g := nextColumns q 30
    let e := nextColumns g 31
    let h := nextColumns e 32
    let k := nextColumns h 32
    let m := nextColumns k 32
    Admissible 29 p ∧
    (carry p 29 = 1 ∧ nextWidth p 29 = 30 ∧
      ∀ i, i < 30 → nextColumns p 29 i = q i) ∧
    (DecimalDigits.value p 29 = 181000000434185658144499999918 ∧
      DecimalDigits.value p 29 % 9 = 4) ∧
    Admissible 30 q ∧
    (q 14 = 11 ∧ q 15 = 11) ∧
    (q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧ q 4 = 9 ∧
      q 5 = 9 ∧ q 6 = 9 ∧ q 7 = 9 ∧ q 8 = 4 ∧ q 9 = 8 ∧ q 10 = 7) ∧
    (∀ i, 4 ≤ i → i < 8 → q i = 9) ∧
    (carry q 30 = 1 ∧ nextWidth q 30 = 31 ∧
      carry g 31 = 1 ∧ nextWidth g 31 = 32 ∧
      carry e 32 = 0 ∧ nextWidth e 32 = 32 ∧
      carry h 32 = 0 ∧ nextWidth h 32 = 32 ∧
      carry k 32 = 0 ∧ nextWidth k 32 = 32) ∧
    g = nextColumns (controlRow 0) 30 ∧
    (∀ i, i < 31 → g i = controlRow 1 i) ∧
    (∀ i, i < 32 → e i = controlRow 2 i) ∧
    (∀ i, i < 32 → h i = controlRow 3 i) ∧
    (∀ i, i < 32 → k i = controlRow 4 i) ∧
    (∀ i, i < 32 → m i = controlRow 5 i) ∧
    (e 9 = 8 ∧ e 10 = 9 ∧
      (∀ i, 10 ≤ i → i < 15 → e i = 9) ∧
      e 15 = 10 ∧ h 15 = 1 ∧ k 15 = 3 ∧ m 15 = 7) ∧
    (∀ i, 10 ≤ i → i ≤ 15 →
      carry e i = 0 ∧ carry h i = 1 ∧ carry k i = 1 ∧
      carry e (32-i) = 1 ∧ carry h (32-i) = 0 ∧ carry k (32-i) = 0) ∧
    (∀ i, i < 32 → m i ≤ 9) ∧
    (DecimalDigits.value q 30 = 1000999994876042239578500000099 ∧
      DecimalDigits.value q 30 % 9 = 8 ∧
      ¬ 3 ∣ DecimalDigits.value q 30 ∧
      DecimalDigits.value q 30 % 11 = 0) ∧
    ((8 : Nat) < 30-4 ∧ (8+2 : Nat) < 15 ∧
      (2*15 : Nat) < 32 ∧ 30 = 2*15 ∧ (29 : Nat) ≤ 30) := by
  dsimp only
  have hold := even_source_boundary_control
  dsimp only at hold
  obtain ⟨_, hprefixOld, _, hsteps, hg, he, hh, hk, hm,
    hrows, hports, hlast, _, hgeometry⟩ := hold
  obtain ⟨hcOld, _, hcg, hwg, hce, hwe, hch, hwh, hck, hwk⟩ := hsteps
  obtain ⟨hcp, hwp, hpred⟩ := checked_predecessor_edge
  obtain ⟨hcq, hwq, hnext⟩ := checked_collision_edge
  obtain ⟨hprefix, hcollar, hcentreLeft, hcentreRight⟩ := checked_source_facts
  have hsame :
      nextColumns collisionRow 30 = nextColumns (controlRow 0) 30 := by
    funext i
    by_cases hi : i < 31
    · exact (hnext ⟨i, hi⟩).trans (hg i hi).symm
    · exact (growing_successor_tail collisionRow hcq hprefix.1
        i (Nat.le_of_not_gt hi)).trans
        (growing_successor_tail (controlRow 0) hcOld hprefixOld.1
          i (Nat.le_of_not_gt hi)).symm
  rw [← hsame] at hcg hwg hce hwe hch hwh hck hwk
    hg he hh hk hm hrows hports hlast
  exact ⟨predecessor_admissible,
    ⟨hcp, hwp, fun i hi => hpred ⟨i, hi⟩⟩,
    checked_residues.1, collision_admissible, ⟨hcentreLeft, hcentreRight⟩,
    hprefix, (fun i hlo hi => hcollar ⟨i, hi⟩ hlo),
    ⟨hcq, hwq, hcg, hwg, hce, hwe, hch, hwh, hck, hwk⟩,
    hsame, hg, he, hh, hk, hm, hrows, hports, hlast,
    checked_residues.2, hgeometry⟩

#print axioms central_eleven_growth_collision_control

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthCollision

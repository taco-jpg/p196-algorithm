import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! Exact phase shifts and actual normalization inlets at the unknown Q seam.
No junction equation or accepted edge is an input to these identities. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem displacement_shift76 (t : Nat) :
    displacement (t + 76) = displacement t + 10 := by
  unfold displacement
  omega

private theorem outer_shift_table : ∀ p : Fin 8,
    outerBands.getD ((p.val + 4) % 8) [] =
      rotL (outerBands.getD p.val []) 10 := by
  decide +kernel

private theorem inner_shift_table : ∀ p : Fin 6,
    innerBands.getD ((p.val + 4) % 6) [] =
      rotL (innerBands.getD p.val []) 2 := by
  decide +kernel

theorem outer_shift76 (t : Nat) :
    (pieces (t + 76)).U = rotL (pieces t).U 10 := by
  have ht : (t + 76) % 8 = (t % 8 + 4) % 8 := by omega
  change outerBands.getD ((t + 76) % 8) [] =
    rotL (outerBands.getD (t % 8) []) 10
  rw [ht]
  exact outer_shift_table ⟨t % 8, Nat.mod_lt _ (by decide)⟩

theorem inner_shift76 (t : Nat) :
    (pieces (t + 76)).V = rotL (pieces t).V 2 := by
  have ht : (t + 76) % 6 = (t % 6 + 4) % 6 := by omega
  change innerBands.getD ((t + 76) % 6) [] =
    rotL (innerBands.getD (t % 6) []) 2
  rw [ht]
  exact inner_shift_table ⟨t % 6, Nat.mod_lt _ (by decide)⟩

/-- The low normalization carry entering Q after the actual left padding. -/
def lowInlet (t : Nat) : Nat :=
  (norm 10 (pieces t).left (mwcU 10 (pieces t).B (pieces t).U)).2

/-- The high normalization carry entering Q after the actual right padding.
The argument is the actual low carry exiting the complete source junction. -/
def highInlet (t e : Nat) : Nat :=
  (norm 10 (pieces t).right.reverse
    ((norm 10 (pieces t).V.reverse
      ((norm 10 (pieces t).C
        ((norm 10 (pieces t).V e).2)).2)).2)).2

private def lowRaw (p s : Nat) : Nat :=
  let B := rootHeads.getD p []
  let U := outerBands.getD p []
  (norm 10 (U.take s) (mwcU 10 B U)).2

private theorem lowInlet_reduce (t : Nat) :
    lowInlet t = lowRaw (t % 8) (displacement t % 20) := by
  rfl

private theorem low_table : ∀ p : Fin 8, ∀ s : Fin 20,
    lowRaw p.val s.val ≤ 1 ∧
    lowRaw ((p.val + 4) % 8) ((s.val + 10) % 20) = lowRaw p.val s.val := by
  decide +kernel

theorem lowInlet_le (t : Nat) : lowInlet t ≤ 1 := by
  rw [lowInlet_reduce]
  exact (low_table ⟨t % 8, Nat.mod_lt _ (by decide)⟩
    ⟨displacement t % 20, Nat.mod_lt _ (by decide)⟩).1

theorem lowInlet_shift76 (t : Nat) : lowInlet (t + 76) = lowInlet t := by
  have ht : (t + 76) % 8 = (t % 8 + 4) % 8 := by omega
  have hs : (displacement t + 10) % 20 = (displacement t % 20 + 10) % 20 := by omega
  rw [lowInlet_reduce, lowInlet_reduce, displacement_shift76, ht, hs]
  exact (low_table ⟨t % 8, Nat.mod_lt _ (by decide)⟩
    ⟨displacement t % 20, Nat.mod_lt _ (by decide)⟩).2

private def highRaw (p s e : Nat) : Nat :=
  let V := innerBands.getD (p % 6) []
  let R := (List.range ((3 - s) % 3)).map (fun j => V.getD ((s + j) % 3) 0)
  let C := (List.range ((2 + (p + 1) / 2) % 6)).map (fun j => V.getD (j % 3) 0)
  (norm 10 R.reverse
    ((norm 10 V.reverse ((norm 10 C ((norm 10 V e).2)).2)).2)).2

private theorem highInlet_reduce (t e : Nat) :
    highInlet t e = highRaw (t % 12) (displacement t % 3) e := by
  have h6 : t % 6 = (t % 12) % 6 := by omega
  have hc : (2 + (t + 1) / 2) % 6 = (2 + (t % 12 + 1) / 2) % 6 := by omega
  have hi : ∀ j, (displacement t + j) % 3 = (displacement t % 3 + j) % 3 := by
    intro j
    omega
  simp only [highInlet, pieces, highRaw, h6, hc, hi]

private theorem high_table : ∀ p : Fin 12, ∀ s : Fin 3, ∀ e : Fin 2,
    highRaw p.val s.val e.val = highRaw p.val s.val 0 ∧
    highRaw p.val s.val e.val ≤ 1 ∧
    highRaw ((p.val + 4) % 12) ((s.val + 1) % 3) e.val =
      highRaw p.val s.val e.val := by
  decide +kernel

theorem highInlet_le (t e : Nat) (he : e ≤ 1) : highInlet t e ≤ 1 := by
  rw [highInlet_reduce]
  exact (high_table ⟨t % 12, Nat.mod_lt _ (by decide)⟩
    ⟨displacement t % 3, Nat.mod_lt _ (by decide)⟩ ⟨e, by omega⟩).2.1

theorem highInlet_independent (t e : Nat) (he : e ≤ 1) :
    highInlet t e = highInlet t 0 := by
  rw [highInlet_reduce, highInlet_reduce]
  exact (high_table ⟨t % 12, Nat.mod_lt _ (by decide)⟩
    ⟨displacement t % 3, Nat.mod_lt _ (by decide)⟩ ⟨e, by omega⟩).1

theorem highInlet_shift76 (t e e' : Nat) (he : e ≤ 1) (he' : e' ≤ 1) :
    highInlet (t + 76) e' = highInlet t e := by
  have ht : (t + 76) % 12 = (t % 12 + 4) % 12 := by omega
  have hs : displacement (t + 76) % 3 = (displacement t % 3 + 1) % 3 := by
    rw [displacement_shift76]
    omega
  rw [highInlet_independent (t + 76) e' he', highInlet_independent t e he]
  rw [highInlet_reduce, highInlet_reduce, ht, hs]
  exact (high_table ⟨t % 12, Nat.mod_lt _ (by decide)⟩
    ⟨displacement t % 3, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩).2.2

#print axioms displacement_shift76
#print axioms outer_shift76
#print axioms inner_shift76
#print axioms lowInlet_le
#print axioms lowInlet_shift76
#print axioms highInlet_le
#print axioms highInlet_independent
#print axioms highInlet_shift76

end N76CycleLift

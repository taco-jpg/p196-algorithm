import P196.Actual196NongrowthAdjacency.Basic

/-!
A three-column obstruction in the original two-layer carry relation.
All adjacent edges share the same product states. The arithmetic proof
does not replace physical carry states with independently chosen witnesses.
-/
namespace P196.Actual196NongrowthAdjacency

open P196.Agent9.InverseFibers

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem low_le_one (p : State) : low p ≤ 1 := by
  have hp := p.isLt
  unfold low
  omega

private theorem high_le_one (p : State) : high p ≤ 1 := by
  unfold high
  omega

private theorem small_quotient_zero (x c : Nat) (hx : x < 9) (hc : c ≤ 1) :
    (x + c) / 10 = 0 := by omega

private theorem eight_output_large (p q : State) : 16 ≤ output 8 p q := by
  have hp := low_le_one p
  have hq := high_le_one q
  simp only [output]
  omega

/-- A low flank on each side forces the middle first output to eight.
Its second output is at least sixteen, contradicting the original edge guard. -/
theorem small_flanks_four_or_fourteen_impossible
    (x y z : Symbol) (p q r s : ProductState)
    (hx : x.val < 9) (hz : z.val < 9)
    (hy : y.val = 4 ∨ y.val = 14)
    (hleft : edgeB x p q = true)
    (hmiddle : edgeB y q r = true)
    (hright : edgeB z r s = true) : False := by
  simp only [edgeB, decide_eq_true_eq] at hleft hmiddle hright
  have hlow : low (first q) = 0 :=
    hleft.1.symm.trans (small_quotient_zero _ _ hx (low_le_one (first p)))
  have hhigh : high (first r) = 0 :=
    hright.2.1.symm.trans (small_quotient_zero _ _ hz (high_le_one (first s)))
  have houtput : output y.val (first q) (first r) = 8 := by
    rcases hy with hy | hy
    · simp only [output, hy, hlow, hhigh]
    · simp only [output, hy, hlow, hhigh]
  have hsmall := hmiddle.2.2.2.2
  rw [houtput] at hsmall
  exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 9 < 16)
    (eight_output_large (second q) (second r)))) hsmall

/-- Both adjacent label tests pass in the explicit three-column obstruction. -/
theorem zero_four_zero_pairwise_compatible :
    Compatible 0 4 ∧ Compatible 4 0 := by decide

/-- Each adjacent pair even has its own exact two-edge witness. -/
theorem zero_four_pair_witness :
    edgeB 0 0 4 = true ∧ edgeB 4 4 5 = true := by decide

theorem four_zero_pair_witness :
    edgeB 4 10 8 = true ∧ edgeB 0 8 0 = true := by decide

/-- The separate pair witnesses cannot be amalgamated into one shared path. -/
theorem zero_four_zero_no_shared_path (p q r s : ProductState) :
    ¬ (edgeB 0 p q = true ∧ edgeB 4 q r = true ∧ edgeB 0 r s = true) := by
  rintro ⟨hleft, hmiddle, hright⟩
  exact small_flanks_four_or_fourteen_impossible 0 4 0 p q r s
    (by decide) (by decide) (Or.inl rfl) hleft hmiddle hright

end P196.Actual196NongrowthAdjacency

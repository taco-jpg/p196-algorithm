import P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage

namespace P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! The accepted numeric width bound leaves only the two initial orbit
rows below width four. Their outer folded coefficients are seven and
fifteen. Thus every actual196 outer-one row has width at least four, and
the complete three-column image constraint needs no width hypothesis. -/

private def digits196 : Nat → Nat :=
  fun i => ([6, 9, 1] : List Nat).getD i 0

private def digits887 : Nat → Nat :=
  fun i => ([7, 8, 8] : List Nat).getD i 0

private theorem canonical196 : Canonical 196 digits196 3 := by
  have hb : ∀ i : Fin 3, digits196 i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i, hi⟩

private theorem canonical887 : Canonical 887 digits887 3 := by
  have hb : ∀ i : Fin 3, digits887 i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i, hi⟩

private theorem canonical_outer_eq
    (n : Nat) (d e : Nat → Nat) (W : Nat)
    (hd : Canonical n d W) (he : Canonical n e 3) :
    columnSum d W 0 = columnSum e 3 0 := by
  have hW : W = 3 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical n d W hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical n e 3 he)
  subst W
  have h := value_injective d e 3 hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  have h0 := h 0 (by decide)
  have h2 := h 2 (by decide)
  simp only [columnSum, reflected, Nat.reduceSub, h0, h2]

/-- Every actual196 row with folded outer coefficient one already has width four. -/
theorem actual196_outer_one_width
    (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W)
    (hzero : columnSum d W 0 = 1) : 4 ≤ W := by
  by_cases hsmall : 4 ≤ W
  · exact hsmall
  · exfalso
    obtain ⟨e, L, he, hlower, _hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
    have hWL : W = L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 t) d W hc).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 t) e L he)
    have hage : t ≤ 1 := by omega
    cases t with
    | zero =>
      have hout := canonical_outer_eq 196 d digits196 W hc canonical196
      have hseven : columnSum digits196 3 0 = 7 := by decide
      omega
    | succ t =>
      have ht : t = 0 := by omega
      subst t
      have hc887 : Canonical 887 d W := hc
      have hout := canonical_outer_eq 887 d digits887 W hc887 canonical887
      have hfifteen : columnSum digits887 3 0 = 15 := by decide
      omega

/-- Unconditional-in-width tail restrictions on the supplied original196 row. -/
theorem actual196_outer_one_tail (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W)
    (hzero : columnSum d W 0 = 1) :
    columnSum d W 1 ≤ 10 ∧ columnSum d W 2 ≤ 18 ∧
      (columnSum d W 1 = 0 → 9 ≤ columnSum d W 2) ∧
      (0 < columnSum d W 1 →
        columnSum d W 1 ≤ columnSum d W 2 + 2 ∧
        columnSum d W 2 ≤ columnSum d W 1 + 9) := by
  exact P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage.actual196_outer_one_tail_constraints
    t d W hc (actual196_outer_one_width t d W hc hzero) hzero

#print axioms P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_width
#print axioms P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail

end P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

import P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks

/-! Transfer the complete prior-clock classification to independently supplied
canonical rows of the SAME ordinary orbit. No inverse witness is selected. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction OuterElevenNinePriorClocks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def CanonicalClockCases (u v r : Nat → Nat) (A B C W : Nat) : Prop :=
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 1 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A ∧ W = A) ∨
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 1 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 7 ∧ columnSum v B 0 = 14 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A + 1 ∧ W = A + 1) ∨
  (carry (columnSum u A) A = 1 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 11 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A + 1 ∧ C = A + 1 ∧ W = A + 1)

private theorem canonical_iter_agree
    (n : Nat) (u q : Nat → Nat) (A k : Nat)
    (hu : Canonical n u A)
    (hrep : ∀ i, i < A → columnSum u A i = q i)
    (v : Nat → Nat) (B : Nat) (hv : Canonical (orbit n k) v B) :
    (iterPairs q A k).1 = B ∧
      ∀ i, i < B → (iterPairs q A k).2 i = columnSum v B i := by
  obtain ⟨e, he, heq⟩ := iterPairs_representation n u q A k hu hrep
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (orbit n k) e v (iterPairs q A k).1 B he hv
  refine ⟨hw, ?_⟩
  intro i hi
  have hip : i < (iterPairs q A k).1 := by omega
  exact (heq i hip).symm.trans (hcols i hip)

/-- The three clocks classify these same four actual rows at arbitrary widths. -/
theorem canonical_three_preceding_clock_classifier
    (n : Nat) (u v r g : Nat → Nat) (A B C W : Nat)
    (hu : Canonical n u A)
    (hv : Canonical (orbit n 1) v B)
    (hr : Canonical (orbit n 2) r C)
    (hg : Canonical (orbit n 3) g W)
    (h0 : columnSum g W 0 = 11) (h1 : columnSum g W 1 = 9) :
    3 ≤ A ∧ 4 ≤ W ∧ CanonicalClockCases u v r A B C W := by
  let q := columnSum u A
  have ha : Admissible A q := NormalizationBridge.canonical_admissible n u A hu
  have hga := NormalizationBridge.canonical_admissible (orbit n 3) g W hg
  have hW : 4 ≤ W := outer119_width_ge_four (columnSum g W) W hga h0 h1
  obtain ⟨hwT, hcolsT⟩ := canonical_iter_agree n u q A 1 hu
    (fun _ _ => rfl) v B hv
  obtain ⟨hwR, hcolsR⟩ := canonical_iter_agree n u q A 2 hu
    (fun _ _ => rfl) r C hr
  obtain ⟨hwQ, hcolsQ⟩ := canonical_iter_agree n u q A 3 hu
    (fun _ _ => rfl) g W hg
  have hq0 : (iterPairs q A 3).2 0 = 11 :=
    (hcolsQ 0 (by omega)).trans h0
  have hq1 : (iterPairs q A 3).2 1 = 9 :=
    (hcolsQ 1 (by omega)).trans h1
  obtain ⟨hA, hcases⟩ := three_preceding_clock_classifier q A ha hq0 hq1
  have hcT :
      carry (iterPairs q A 1).2 (iterPairs q A 1).1 =
        carry (columnSum v B) B := by
    rw [hwT]
    exact carry_congr_upto _ _ B hcolsT B (Nat.le_refl B)
  have hcR :
      carry (iterPairs q A 2).2 (iterPairs q A 2).1 =
        carry (columnSum r C) C := by
    rw [hwR]
    exact carry_congr_upto _ _ C hcolsR C (Nat.le_refl C)
  have hhT := hcolsT 0 hv.1
  have hhR := hcolsR 0 hr.1
  refine ⟨hA, hW, ?_⟩
  rcases hcases with
    ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩ |
    ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩ |
    ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩
  · exact Or.inl ⟨cu, hcT.symm.trans cv, hcR.symm.trans cr,
      hu0, hhT.symm.trans hv0, hhR.symm.trans hr0,
      hwT.symm.trans hB, hwR.symm.trans hC, hwQ.symm.trans hW⟩
  · exact Or.inr (Or.inl ⟨cu, hcT.symm.trans cv, hcR.symm.trans cr,
      hu0, hhT.symm.trans hv0, hhR.symm.trans hr0,
      hwT.symm.trans hB, hwR.symm.trans hC, hwQ.symm.trans hW⟩)
  · exact Or.inr (Or.inr ⟨cu, hcT.symm.trans cv, hcR.symm.trans cr,
      hu0, hhT.symm.trans hv0, hhR.symm.trans hr0,
      hwT.symm.trans hB, hwR.symm.trans hC, hwQ.symm.trans hW⟩)

/-- Q and the independently supplied predecessors remain the literal
original196 rows, including the incoming head and independent widths. -/
def Earlier119Clock (t W : Nat) (g : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t - 3)) g W ∧
  columnSum g W 0 = 11 ∧ columnSum g W 1 = 9 ∧
  ∀ (u : Nat → Nat) (A : Nat), Canonical (orbit 196 (t - 6)) u A →
    ∀ (v : Nat → Nat) (B : Nat), Canonical (orbit 196 (t - 5)) v B →
      ∀ (r : Nat → Nat) (C : Nat), Canonical (orbit 196 (t - 4)) r C →
        3 ≤ A ∧ 4 ≤ W ∧ CanonicalClockCases u v r A B C W

/-- A necessary actual196 ancestry restriction; no family is excluded. -/
theorem actual196_three_preceding_clock_classifier
    (t W : Nat) (g : Nat → Nat) (ht : 6 ≤ t)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (h0 : columnSum g W 0 = 11) (h1 : columnSum g W 1 = 9) :
    Earlier119Clock t W g := by
  refine ⟨hg, h0, h1, ?_⟩
  intro u A hu v B hv r C hr
  have hv' : Canonical (orbit (orbit 196 (t - 6)) 1) v B := by
    rw [← LychrelCertificates.orbit_add 196 (t - 6) 1,
      show t - 6 + 1 = t - 5 by omega]
    exact hv
  have hr' : Canonical (orbit (orbit 196 (t - 6)) 2) r C := by
    rw [← LychrelCertificates.orbit_add 196 (t - 6) 2,
      show t - 6 + 2 = t - 4 by omega]
    exact hr
  have hg' : Canonical (orbit (orbit 196 (t - 6)) 3) g W := by
    rw [← LychrelCertificates.orbit_add 196 (t - 6) 3,
      show t - 6 + 3 = t - 3 by omega]
    exact hg
  exact canonical_three_preceding_clock_classifier
    (orbit 196 (t - 6)) u v r g A B C W hu hv' hr' hg' h0 h1

#print axioms canonical_three_preceding_clock_classifier
#print axioms actual196_three_preceding_clock_classifier
end P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical

import P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit
import P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations
import P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry

/-! Canonical second-column correlations for the SAME four ordinary rows,
with the extra original196 ancestry restriction at t >= 8. The incoming
g row remains distinct from the selected postgrowth e row. No generic
clock classification, scalar support, or ancestry exclusion is reproved. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical
open P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations
open P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry
open Direct196Nongrowth.StrongEntryFrontier
open Direct196Nongrowth.OuterElevenNinePriorFirstHit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The original clocks, outer coefficients, and independent canonical
widths are retained together with each correlated second-column triple. -/
def CanonicalCorrelatedClockCases
    (u v r : Nat → Nat) (A B C W : Nat) : Prop :=
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 1 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A ∧ W = A ∧
    Triples000 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 1 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 7 ∧ columnSum v B 0 = 14 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A + 1 ∧ W = A + 1 ∧
    Triples010 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
  (carry (columnSum u A) A = 1 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 11 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A + 1 ∧ C = A + 1 ∧ W = A + 1 ∧
    Triples100 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1))

/-- Only the generic 100 alternative with initial second coefficient sixteen
is removed. The 000 and 010 alternatives retain their full original triples. -/
def CanonicalSharpenedClockCases
    (u v r : Nat → Nat) (A B C W : Nat) : Prop :=
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 1 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A ∧ W = A ∧
    Triples000 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
  (carry (columnSum u A) A = 0 ∧
    carry (columnSum v B) B = 1 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 7 ∧ columnSum v B 0 = 14 ∧ columnSum r C 0 = 5 ∧
    B = A ∧ C = A + 1 ∧ W = A + 1 ∧
    Triples010 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
  (carry (columnSum u A) A = 1 ∧
    carry (columnSum v B) B = 0 ∧ carry (columnSum r C) C = 0 ∧
    columnSum u A 0 = 11 ∧ columnSum v B 0 = 2 ∧ columnSum r C 0 = 5 ∧
    B = A + 1 ∧ C = A + 1 ∧ W = A + 1 ∧
    (columnSum u A 1 = 7 ∧ columnSum v B 1 = 9 ∧ columnSum r C 1 = 9))

/-- Consume the existing clock and second-correlation theorems, transporting
their SAME physical columns to the four independently supplied canonical rows. -/
theorem canonical_three_preceding_second_correlations
    (n : Nat) (u v r g : Nat → Nat) (A B C W : Nat)
    (hu : Canonical n u A)
    (hv : Canonical (orbit n 1) v B)
    (hr : Canonical (orbit n 2) r C)
    (hg : Canonical (orbit n 3) g W)
    (h0 : columnSum g W 0 = 11) (h1 : columnSum g W 1 = 9) :
    3 ≤ A ∧ 4 ≤ W ∧
      (columnSum r C 1 = 9 ∨ columnSum r C 1 = 14) ∧
      CanonicalCorrelatedClockCases u v r A B C W := by
  obtain ⟨hA, hW, hclock⟩ := canonical_three_preceding_clock_classifier
    n u v r g A B C W hu hv hr hg h0 h1
  have hBC : 3 ≤ B ∧ 3 ≤ C := by
    rcases hclock with hc | hc | hc
    all_goals
      rcases hc with ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩
      constructor <;> omega
  let q := columnSum u A
  have ha : Admissible A q := NormalizationBridge.canonical_admissible n u A hu
  have halign (k : Nat) (z : Nat → Nat) (D : Nat)
      (hz : Canonical (orbit n k) z D) :
      (iterPairs q A k).1 = D ∧
        ∀ i, i < D → (iterPairs q A k).2 i = columnSum z D i := by
    obtain ⟨f, hf, hrep⟩ :=
      iterPairs_representation n u q A k hu (fun _ _ => rfl)
    obtain ⟨hw, hcols⟩ := canonical_columns_agree
      (orbit n k) f z (iterPairs q A k).1 D hf hz
    refine ⟨hw, ?_⟩
    intro i hi
    have hip : i < (iterPairs q A k).1 := by omega
    exact (hrep i hip).symm.trans (hcols i hip)
  obtain ⟨hwT, hcolsT⟩ := halign 1 v B hv
  obtain ⟨hwR, hcolsR⟩ := halign 2 r C hr
  obtain ⟨hwQ, hcolsQ⟩ := halign 3 g W hg
  have hq0 : (iterPairs q A 3).2 0 = 11 :=
    (hcolsQ 0 (by omega)).trans h0
  have hq1 : (iterPairs q A 3).2 1 = 9 :=
    (hcolsQ 1 (by omega)).trans h1
  obtain ⟨hlast, hsecond⟩ := correlated_second_classification q A ha hq0 hq1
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
  have hT1 := hcolsT 1 (by omega)
  have hR1 := hcolsR 1 (by omega)
  have hrone : columnSum r C 1 = 9 ∨ columnSum r C 1 = 14 := by
    simpa only [hR1] using hlast
  have hnew :
      (carry (columnSum u A) A = 0 ∧ carry (columnSum v B) B = 0 ∧
        carry (columnSum r C) C = 0 ∧
        Triples000 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
      (carry (columnSum u A) A = 0 ∧ carry (columnSum v B) B = 1 ∧
        carry (columnSum r C) C = 0 ∧
        Triples010 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) ∨
      (carry (columnSum u A) A = 1 ∧ carry (columnSum v B) B = 0 ∧
        carry (columnSum r C) C = 0 ∧
        Triples100 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)) := by
    simpa only [SecondCases, hcT, hcR, hT1, hR1] using hsecond
  refine ⟨hA, hW, hrone, ?_⟩
  rcases hclock with hc | hc | hc
  · rcases hc with ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩
    rcases hnew with hs | hs | hs
    · exact Or.inl ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW, hs.2.2.2⟩
    · have hbad := hs.2.1
      omega
    · have hbad := hs.1
      omega
  · rcases hc with ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩
    rcases hnew with hs | hs | hs
    · have hbad := hs.2.1
      omega
    · exact Or.inr (Or.inl
        ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW, hs.2.2.2⟩)
    · have hbad := hs.1
      omega
  · rcases hc with ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW⟩
    rcases hnew with hs | hs | hs
    · have hbad := hs.1
      omega
    · have hbad := hs.1
      omega
    · exact Or.inr (Or.inr
        ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW, hs.2.2.2⟩)

/-- Retain the exact old actual196 clock certificate, then add the sharpened
second-column disjunction for every canonical representation of the SAME
three earlier integers. Incoming g is the row at time t-3. -/
def Earlier119SharpenedSecondClock (t W : Nat) (g : Nat → Nat) : Prop :=
  Earlier119Clock t W g ∧
  ∀ (u : Nat → Nat) (A : Nat), Canonical (orbit 196 (t-6)) u A →
    ∀ (v : Nat → Nat) (B : Nat), Canonical (orbit 196 (t-5)) v B →
      ∀ (r : Nat → Nat) (C : Nat), Canonical (orbit 196 (t-4)) r C →
        3 ≤ A ∧ 4 ≤ W ∧
          (columnSum r C 1 = 9 ∨ columnSum r C 1 = 14) ∧
          CanonicalSharpenedClockCases u v r A B C W

/-- Since the actual initial row occurs at t-6 >= 2, its head cannot be
(11,16). This removes just that generic 100 alternative. -/
theorem actual196_sharpened_prior119_classifier
    (t W : Nat) (g : Nat → Nat) (ht : 8 ≤ t)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (h0 : columnSum g W 0 = 11) (h1 : columnSum g W 1 = 9) :
    Earlier119SharpenedSecondClock t W g := by
  refine ⟨actual196_three_preceding_clock_classifier
    t W g (by omega) hg h0 h1, ?_⟩
  intro u A hu v B hv r C hr
  have hv' : Canonical (orbit (orbit 196 (t-6)) 1) v B := by
    rw [← LychrelCertificates.orbit_add 196 (t-6) 1,
      show t-6+1 = t-5 by omega]
    exact hv
  have hr' : Canonical (orbit (orbit 196 (t-6)) 2) r C := by
    rw [← LychrelCertificates.orbit_add 196 (t-6) 2,
      show t-6+2 = t-4 by omega]
    exact hr
  have hg' : Canonical (orbit (orbit 196 (t-6)) 3) g W := by
    rw [← LychrelCertificates.orbit_add 196 (t-6) 3,
      show t-6+3 = t-3 by omega]
    exact hg
  obtain ⟨hA, hW, hlast, hcases⟩ :=
    canonical_three_preceding_second_correlations
      (orbit 196 (t-6)) u v r g A B C W hu hv' hr' hg' h0 h1
  refine ⟨hA, hW, hlast, ?_⟩
  rcases hcases with hc | hc | hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · rcases hc with ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW, htrip⟩
    have hne := actual196_after_two_no_head_eleven_sixteen
      (t-6) u A (by omega) hu hu0
    rcases htrip with hseven | hsixteen
    · exact Or.inr (Or.inr
        ⟨cu, cv, cr, hu0, hv0, hr0, hB, hC, hW, hseven⟩)
    · exact False.elim (hne hsixteen.1)

/-- Every original selected first-hit argument and the complete old record
are preserved. The new conditional refinement explicitly tests incoming g,
not the independent postgrowth e row. -/
theorem complete119_first_hit_sharpened_prior_classification
    (t L k W : Nat) (d e g : Nat → Nat)
    (hold : StrongEntryProfiledRun t L k W d e g)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hz : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hg : Canonical (orbit 196 (t-k)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t-k < s → s ≤ t →
      ∀ (a : Nat → Nat) (A : Nat),
        Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0) :
    Complete119FirstHit t L k W d e g ∧
      (k = 3 → columnSum g W 0 = 11 → columnSum g W 1 = 9 →
        Earlier119SharpenedSecondClock t W g) := by
  refine ⟨complete119_first_hit_prior_classification
    t L k W d e g hold ht hcan hfirst hpal hz hlow hk hk4 hg hov hlater, ?_⟩
  intro hk3 h0 h1
  subst k
  exact actual196_sharpened_prior119_classifier t W g (by omega) hg h0 h1

#print axioms canonical_three_preceding_second_correlations
#print axioms actual196_sharpened_prior119_classifier
#print axioms complete119_first_hit_sharpened_prior_classification
end P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations

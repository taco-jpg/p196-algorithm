import P196.Orbit196.NongrowthWindows.Predecessors.OuterOne17159Fifth
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix10690Ancestry
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix17159RemainingAncestry

/-!
Composition of the complete actual-source alternatives for prefix (1,7,15,9).
Each import requires accepted source/object/type receipts before acceptance.
The generic exclusion requires five actual steps from a positive seed.
The final 196 interface also checks its five earlier canonical rows.
Status: excluded complete draft; native verification pending.
-/
namespace P196.Direct196Nongrowth.Prefix17159AfterFive

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.OuterOne17159Fifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Every alternative describes the supplied canonical predecessor itself. -/
theorem canonical_source_cases
    (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) f N)
    (hN : 4 ≤ N)
    (h0 : columnSum f N 0 = 1) (h1 : columnSum f N 1 = 7)
    (h2 : columnSum f N 2 = 15) (h3 : columnSum f N 3 = 9) :
    7 ≤ W ∧
      ((columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 9 ∧ columnSum e W 3 = 0) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 18 ∧ columnSum e W 3 = 0) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 18 ∧ columnSum e W 3 = 9) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 15 ∧
          columnSum e W 2 = 18)) := by
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨g, hg, hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) g f (nextWidth q W) N hg ht
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum f N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hz : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega), h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega), h1]
  have htwo : nextColumns q W 2 = 15 := by rw [hagree 2 (by omega), h2]
  have hthree : nextColumns q W 3 = 9 := by rw [hagree 3 (by omega), h3]
  obtain ⟨_hg, hW, hq0, _hc1, hcases, htail, _hdelay, _hbound⟩ :=
    prefix_17159_source q W ha (by omega) hz hone htwo hthree
  rcases hcases with hA | hB | hC
  · obtain ⟨hq1, _hc2, _hb2, _he2, hq2, _hc3, hb3⟩ := hA
    rcases htail with hzero | hnine
    · exact ⟨hW, Or.inl ⟨hq0, hq1, hq2, hzero.1⟩⟩
    · have hback : carry q (W-3) = 1 := hnine.2.2.1
      omega
  · obtain ⟨hq1, _hc2, _hb2, _he2, hq2, _hc3⟩ := hB
    rcases htail with hzero | hnine
    · exact ⟨hW, Or.inr (Or.inl ⟨hq0, hq1, hq2, hzero.1⟩)⟩
    · exact ⟨hW, Or.inr (Or.inr (Or.inl ⟨hq0, hq1, hq2, hnine.1⟩))⟩
  · obtain ⟨hq1, _hc2, _hb2, _he2, hq2, _hc3⟩ := hC
    exact ⟨hW, Or.inr (Or.inr (Or.inr ⟨hq0, hq1, hq2⟩))⟩

/-- No positive orbit has prefix (1,7,15,9) at depth at least five. -/
theorem numeric_after_five_no_prefix
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) := by
  intro hp
  obtain ⟨hL, h0, h1, h2, h3⟩ := hp
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e, W, hsource⟩ := canonical_exists
    (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  obtain ⟨hW, hcases⟩ := canonical_source_cases
    (orbit n (t-1)) e d W L hsource htarget hL h0 h1 h2 h3
  rcases hcases with hA | hB | hC | hD
  · obtain ⟨hq0, hq1, hq2, hq3⟩ := hA
    apply P196.Direct196Nongrowth.Prefix10690Ancestry.numeric_after_four_no_prefix
      n (t-1) hn (by omega) e W hsource
    exact ⟨by omega, hq0, hq1, hq2, hq3⟩
  · obtain ⟨hq0, hq1, hq2, hq3⟩ := hB
    apply P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_two_no_106180
      n (t-1) hn (by omega) e W hsource
    exact ⟨by omega, hq0, hq1, hq2, hq3⟩
  · obtain ⟨hq0, hq1, hq2, hq3⟩ := hC
    apply P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_four_no_106189
      n (t-1) hn (by omega) e W hsource
    exact ⟨by omega, hq0, hq1, hq2, hq3⟩
  · obtain ⟨hq0, hq1, hq2⟩ := hD
    apply P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_one_no_101518
      n (t-1) hn (by omega) e W hsource
    exact ⟨by omega, hq0, hq1, hq2⟩

private def earlyWidth (t : Nat) : Nat :=
  if t < 2 then 3 else if t < 4 then 4 else 5

private def digits (n i : Nat) : Nat := (n / 10 ^ i) % 10

/-- Exact finite canonical certificate, transported to any canonical display. -/
theorem actual196_before_five_outer_ne_one
    (t : Nat) (ht : t < 5) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    columnSum d L 0 ≠ 1 := by
  have hcert : ∀ u : Fin 5,
      (0 < earlyWidth u.val ∧
       0 < digits (orbit 196 u.val) (earlyWidth u.val-1) ∧
       value (digits (orbit 196 u.val)) (earlyWidth u.val) = orbit 196 u.val) ∧
      columnSum (digits (orbit 196 u.val)) (earlyWidth u.val) 0 ≠ 1 := by
    decide
  obtain ⟨hc, houter⟩ := hcert ⟨t, ht⟩
  have hcanonical : Canonical (orbit 196 t) (digits (orbit 196 t)) (earlyWidth t) := by
    refine ⟨hc.1, ?_, hc.2.1, hc.2.2⟩
    intro i _hi
    have hm := Nat.mod_lt (orbit 196 t / 10 ^ i) (by decide : 0 < 10)
    unfold digits
    omega
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) (digits (orbit 196 t)) d (earlyWidth t) L hcanonical hd
  have he : columnSum (digits (orbit 196 t)) (earlyWidth t) 0 = columnSum d L 0 :=
    hcols 0 hc.1
  intro hbad
  exact houter (he.trans hbad)

/-- Unconditional exclusion at every time of the actual decimal196 orbit. -/
theorem actual196_no_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) := by
  by_cases hlate : 5 ≤ t
  · exact numeric_after_five_no_prefix 196 t (by decide) hlate d L hd
  · intro hp
    exact actual196_before_five_outer_ne_one t (by omega) d L hd hp.2.1

#print axioms canonical_source_cases
#print axioms numeric_after_five_no_prefix
#print axioms actual196_before_five_outer_ne_one
#print axioms actual196_no_prefix

end P196.Direct196Nongrowth.Prefix17159AfterFive

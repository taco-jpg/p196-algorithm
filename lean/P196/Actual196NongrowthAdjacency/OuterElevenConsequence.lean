import P196.Actual196NongrowthAdjacency.OuterElevenSupport
import P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-! Excluded uncompiled composition draft. Three prior zero terminal carries
remain explicit premises. The actual positive predecessor is preserved. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenConsequence
open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def Remaining (z : Nat) : Prop := z ∈ [0,2,3,9,11,14]
instance (z : Nat) : Decidable (Remaining z) := by
  unfold Remaining
  infer_instance

private theorem scalar_residual
    (a b c z h k j x y v w hn kn jn : Nat)
    (hs : Support a b c z h k j)
    (ht : ThirdData a b c h k j x y v w hn kn jn)
    (hi : a ≤ x + 2) :
    Remaining z ∧
      (z = 14 → a = 9 ∧ x = 7 ∧ y = 14 ∧ v = 9 ∧ w = 9 ∧
        hn = 0 ∧ kn = 0 ∧ jn = 0) := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact False.elim (two_zero_high_excludes 8 16 12 0
      x y v w hn kn jn ht (by decide) (by decide) hi)
  · exact False.elim (two_zero_high_excludes 8 16 12 1
      x y v w hn kn jn ht (by decide) (by decide) hi)
  · exact ⟨by decide, by intro hz; omega⟩
  · exact ⟨by decide, by intro hz; omega⟩
  · exact False.elim (two_zero_high_excludes 9 18 16 0
      x y v w hn kn jn ht (by decide) (by decide) hi)
  · exact False.elim (two_zero_high_excludes 9 18 16 1
      x y v w hn kn jn ht (by decide) (by decide) hi)
  · refine ⟨by decide, ?_⟩
    intro _
    exact ⟨rfl, fourteen_third_forced x y v w hn kn jn ht hi⟩

/-- Four excluded outputs 和 the exact remaining14 third-column state. -/
theorem physical_residual (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U)
    (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hallowed : Allowed (Q U L 1))
    (hincoming : U 1 ≤ U 2 + 2) :
    Remaining (Q U L 1) ∧
      (Q U L 1 = 14 →
        U 1 = 9 ∧ U 2 = 7 ∧ T U L 2 = 14 ∧ R U L 2 = 9 ∧
        Q U L 2 = 9 ∧ carry U (L - 3) = 0 ∧
        carry (T U L) (L - 3) = 0 ∧
        carry (R U L) (L - 3) = 0) := by
  have hs : ScalarData (U 1) (T U L 1) (R U L 1) (Q U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    rcases second_column_data U L hU hL hcU hcT hcR hQ with
      ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg⟩
    exact ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg, hallowed⟩
  have ht : ThirdData (U 1) (T U L 1) (R U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) :=
    third_column_data U L hU hL hcU hcT hcR hQ
  exact scalar_residual _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((scalar_support_iff _ _ _ _ _ _ _).mp hs) ht hincoming

/-- The SAME canonical predecessor supplies the accepted incoming bound. -/
theorem canonical_successor_residual
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hallowed : Allowed (Q (columnSum e L) L 1)) :
    Remaining (Q (columnSum e L) L 1) ∧
      (Q (columnSum e L) L 1 = 14 →
        (columnSum e L) 1 = 9 ∧ (columnSum e L) 2 = 7 ∧ T (columnSum e L) L 2 = 14 ∧ R (columnSum e L) L 2 = 9 ∧
        Q (columnSum e L) L 2 = 9 ∧ carry (columnSum e L) (L - 3) = 0 ∧
        carry (T (columnSum e L) L) (L - 3) = 0 ∧
        carry (R (columnSum e L) L) (L - 3) = 0) := by
  have hU := NormalizationBridge.canonical_admissible (step n) e L htarget
  have hzero := (outer_chain (columnSum e L) L hU hL hcU hcT hcR hQ).1
  have hb := IncomingPredecessorPrefix.canonical_output_outer_one_next_bound
    n d e W L hsource htarget hL hzero
  exact physical_residual (columnSum e L) L hU hL hcU hcT hcR hQ hallowed hb

/-- Arbitrary positive orbit time, with all three literal prior zero carries. -/
theorem numeric_after_one_residual
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (e : Nat → Nat) (L : Nat)
    (htarget : Canonical (orbit n t) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hallowed : Allowed (Q (columnSum e L) L 1)) :
    Remaining (Q (columnSum e L) L 1) ∧
      (Q (columnSum e L) L 1 = 14 →
        (columnSum e L) 1 = 9 ∧ (columnSum e L) 2 = 7 ∧ T (columnSum e L) L 2 = 14 ∧ R (columnSum e L) L 2 = 9 ∧
        Q (columnSum e L) L 2 = 9 ∧ carry (columnSum e L) (L - 3) = 0 ∧
        carry (T (columnSum e L) L) (L - 3) = 0 ∧
        carry (R (columnSum e L) L) (L - 3) = 0) := by
  have hs : t - 1 + 1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t - 1) 1
  rw [hs] at he
  have hcan : Canonical (step (orbit n (t - 1))) e L := by
    change Canonical (orbit (orbit n (t - 1)) 1) e L
    rw [← he]
    exact htarget
  obtain ⟨d, W, hd⟩ := canonical_exists (orbit n (t - 1)) (orbit_positive n hn _)
  exact canonical_successor_residual (orbit n (t - 1)) d e W L hd hcan
    hL hcU hcT hcR hQ hallowed

#print axioms physical_residual
#print axioms canonical_successor_residual
#print axioms numeric_after_one_residual
end P196.Actual196NongrowthAdjacency.OuterElevenConsequence

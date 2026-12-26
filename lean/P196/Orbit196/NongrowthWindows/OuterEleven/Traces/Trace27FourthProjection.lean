import P196.Orbit196.NongrowthWindows.OuterEleven.ResidualComposition
import P196.Orbit196.NongrowthWindows.OuterEleven.Traces.Trace27FourthScalar

/-!
SOURCE_ONLY. SAME-history trace27 fourth-coordinate projection.
The complete original positive predecessor, literal0001000 history and
eighth-output palindrome remain explicit. This does not exclude the branch.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem physical_second_support (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hallowed : Allowed (Q U L 1)) :
    Support (U 1) (T U L 1) (R U L 1) (Q U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
  apply (scalar_support_iff _ _ _ _ _ _ _).mp
  rcases second_column_data U L hU hL hcU hcT hcR hQ with
    ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg⟩
  exact ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg, hallowed⟩

private theorem two_coordinates (a b c h k j : Nat)
    (hs : Support a b c 2 h k j) :
    a = 7 ∧ b = 15 ∧ c = 11 ∧ h = 1 ∧ k = 1 ∧ j = 0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨hca, hcb, hcc, hcz, hch, hck, hcj⟩
  all_goals omega

/-- The same physical fourth columns, including all reflected carry overlaps. -/
private theorem trace27_fourth_data (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hTone : T U L 1 = 15) (hRone : R U L 1 = 11)
    (hUtwo : U 2 = 15) (hTtwo : T U L 2 = 11) (hRtwo : R U L 2 = 3)
    (hUhigh : carry U (L - 3) = 1)
    (hThigh : carry (T U L) (L - 3) = 0)
    (hRhigh : carry (R U L) (L - 3) = 0) :
    ThirdData 15 11 3 1 0 0 (U 3) (T U L 3) (R U L 3) (Q U L 3)
      (carry U (L - 4)) (carry (T U L) (L - 4))
      (carry (R U L) (L - 4)) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow1, hTlow1, hRlow1, _, _, _⟩ :=
    outer_chain U L hU (by omega) hcU hcT hcR hQ
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    omega
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    omega
  have hRlow2 : carry (R U L) 2 = 1 := by
    change (R U L 1 + carry (R U L) 1) / 10 = 1
    omega
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    omega
  have hTlow3 : carry (T U L) 3 = 1 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 1
    omega
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    omega
  have hi : 3 < L := by omega
  have hindex : L - 1 - 3 = L - 4 := by omega
  have hUtransition := (folded_carry_transition U L 3 hi hU.2.2.2.1).2
  have hTtransition := (folded_carry_transition (T U L) L 3 hi hT.2.2.2.1).2
  have hRtransition := (folded_carry_transition (R U L) L 3 hi hR.2.2.2.1).2
  rw [hindex, hUhigh] at hUtransition
  rw [hindex, hThigh] at hTtransition
  rw [hindex, hRhigh] at hRtransition
  have hUemit := folded_emission_no_overflow U L 3 hi hU.2.2.2.1 hcU
  have hTemit := folded_emission_no_overflow (T U L) L 3 hi hT.2.2.2.1 hcT
  have hRemit := folded_emission_no_overflow (R U L) L 3 hi hR.2.2.2.1 hcR
  simp only [hindex, hUlow3] at hUemit
  simp only [hindex, hTlow3] at hTemit
  simp only [hindex, hRlow3] at hRemit
  exact ⟨hU.2.2.1 3 hi, hT.2.2.1 3 hi, hR.2.2.1 3 hi,
    carry_bounded U L hU.2.2.1 (L - 4) (by omega),
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (by omega),
    carry_bounded (R U L) L hR.2.2.1 (L - 4) (by omega),
    hUtransition, hUemit, hTtransition, hTemit, hRtransition, hRemit⟩

/-- Same positive predecessor and full future palindrome, with no selected
new inverse word or independently chosen reflected carry. -/
theorem canonical_successor_two_fourth_projection
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hg : carry (Q (columnSum e L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum e L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step (step (step (step (step (n))))))))))
    (hQone : Q (columnSum e L) L 1 = 2) :
    4 ≤ L ∧ columnSum e L 0 = 1 ∧ columnSum e L 1 = 7 ∧
      columnSum e L 2 = 15 ∧ columnSum e L 3 ∈ [9,10,11,14] := by
  let U := columnSum e L
  change Q U L 1 = 2 at hQone
  have hU : Admissible L U :=
    NormalizationBridge.canonical_admissible (step n) e L htarget
  have hzero : U 0 = 1 := (outer_chain U L hU hL hcU hcT hcR hQ).1
  have hallowed : Allowed (Q U L 1) := by rw [hQone]; decide
  have hs := physical_second_support U L hU hL hcU hcT hcR hQ hallowed
  have hs2 : Support (U 1) (T U L 1) (R U L 1) 2
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    simpa only [hQone] using hs
  obtain ⟨hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2⟩ :=
    two_coordinates _ _ _ _ _ _ hs2
  have ht : ThirdData (U 1) (T U L 1) (R U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) :=
    third_column_data U L hU hL hcU hcT hcR hQ
  rw [hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2] at ht
  have hQtwo : Q U L 2 = 7 :=
    OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
      n d e W L hsource htarget hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone
  have hthird := OuterElevenForwardPrefix.two_third_of_backward_data
    (U 2) (T U L 2) (R U L 2) (Q U L 2)
    (carry U (L - 3)) (carry (T U L) (L - 3))
    (carry (R U L) (L - 3)) ht (Or.inl hQtwo)
  rcases hthird with hseven | hsixteen
  · obtain ⟨hUtwo, hTtwo, hRtwo, _hQtwo, hUhigh3, hThigh3, hRhigh3⟩ := hseven
    have hL4 : 4 ≤ L := by
      by_cases hgood : 4 ≤ L
      · exact hgood
      · have hwidth : L = 3 := by omega
        have hsym := hU.2.2.2.1 0 (by omega)
        have hoverlap : U 0 = U 2 := by simpa only [hwidth] using hsym
        omega
    have hfourth := trace27_fourth_data U L hU hL4 hcU hcT hcR hQ
      hUone hTone hRone hUtwo hTtwo hRtwo hUhigh3 hThigh3 hRhigh3
    have hprojection := OuterElevenTrace27FourthScalar.fourth_projection
      (U 3) (T U L 3) (R U L 3) (Q U L 3)
      (carry U (L - 4)) (carry (T U L) (L - 4))
      (carry (R U L) (L - 4)) hfourth
    exact ⟨hL4, hzero, hUone, hUtwo, hprojection⟩
  · obtain ⟨_, _, _, hbad, _, _, _⟩ := hsixteen
    omega

#print axioms canonical_successor_two_fourth_projection
end P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection

import P196.Actual196NongrowthAdjacency.OuterElevenSupport

namespace P196.Actual196NongrowthAdjacency.OuterElevenSupport

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The same physical trace36 cannot have a fourth source coefficient at most nine.
All rows are the literal successive rows at the original width. The reflected
inner index may be zero when the width is four; no disjointness is assumed. -/
theorem trace36_fourth_contradiction (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 16)
    (hTone : T U L 1 = 15) (hTtwo : T U L 2 = 13)
    (hUhigh : carry U (L - 3) = 1)
    (hRhigh : carry (R U L) (L - 3) = 1)
    (hsmall : U 3 ≤ 9) : False := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow1, hTlow1, _, _, _, _⟩ :=
    outer_chain U L hU (by omega) hcU hcT hcR hQ
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    omega
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    omega
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    omega
  have hTlow3 : carry (T U L) 3 = 1 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 1
    omega
  have hi : 3 < L := by omega
  have hindex : L - 1 - 3 = L - 4 := by omega
  have hUinner := carry_bounded U L hU.2.2.1 (L - 4) (by omega)
  have hTinner := carry_bounded (T U L) L hT.2.2.1 (L - 4) (by omega)
  have hRinner := carry_bounded (R U L) L hR.2.2.1 (L - 4) (by omega)
  have hUtransition := (folded_carry_transition U L 3 hi hU.2.2.2.1).2
  rw [hindex, hUhigh] at hUtransition
  have hUfour : U 3 = 9 ∧ carry U (L - 4) = 1 := by
    omega
  have hUemit := folded_emission_no_overflow U L 3 hi hU.2.2.2.1 hcU
  rw [hindex, hUlow3, hUfour.1, hUfour.2] at hUemit
  have hTthree : T U L 3 = 0 := hUemit
  have hTemit := folded_emission_no_overflow (T U L) L 3 hi hT.2.2.2.1 hcT
  rw [hindex, hTlow3, hTthree] at hTemit
  have hRsmall : R U L 3 ≤ 2 := by
    change nextColumns (T U L) L 3 ≤ 2
    omega
  have hRtransition :=
    (folded_carry_transition (R U L) L 3 hi hR.2.2.2.1).2
  rw [hindex, hRhigh] at hRtransition
  omega

#print axioms trace36_fourth_contradiction

end P196.Actual196NongrowthAdjacency.OuterElevenSupport

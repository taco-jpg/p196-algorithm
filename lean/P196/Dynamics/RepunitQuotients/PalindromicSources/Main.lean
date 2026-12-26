import P196.Dynamics.RepunitQuotients.PalindromicSources.LiteralPrefix

/-! The complete palindromic-count source family, including all alternative
guarded realizations, is linked to the actual predecessor and nonrestart theorems. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral X07GuardBridge PaperX07Predecessors DecimalQuantitativeMass

/-- A quotient from the whole literal signed-difference construction in Section 2.
The digits may be any bounded realization; the charge adjustment is not prescribed. -/
def FamilySource (q : Nat) : Prop :=
  ∃ counts A : List Nat, counts ≠ [] ∧ counts.reverse = counts ∧
    (∀ a ∈ A, a < 10) ∧ signedDifferences A = signedWord counts ∧
    q = 10 ^ width counts - val 10 A ∧ Guarded (width counts) q

theorem constructed_family_source (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) : FamilySource (quotient counts) :=
  ⟨counts, sourceA counts, hne, hpal, sourceA_bounded counts,
    source_signed_differences counts hpal, rfl, source_guard counts⟩

theorem family_source_prefix (q : Nat) (hq : FamilySource q) : prefixOf q = doubling := by
  obtain ⟨counts, A, hne, hpal, ha, hd, rfl, hg⟩ := hq
  exact realization_prefix counts A hne hpal ha hd hg

theorem family_source_length_lower (q : Nat) (hq : FamilySource q) : 14 ≤ decimalLength q := by
  obtain ⟨counts, A, hne, hpal, ha, hd, rfl, hg⟩ := hq
  rw [realization_quotient_length counts A hne hpal ha hd hg]
  exact width_ge counts hne

theorem family_source_history_bound (q c : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hs : FamilySource (quotientOrbit q c)) : c ≤ 1 := by
  have hl := family_source_length_lower _ hs
  exact doubling_history_bound q c hq hc (by omega) (family_source_prefix _ hs)

theorem preceding_family_return_bound (h q k Q t c : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q)
    (hreturn : Lychrel196.orbit ((10 ^ h - 1) * q) t = (10 ^ k - 1) * Q)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit Q j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit Q c))
    (hs : FamilySource (quotientOrbit Q c)) : 2 * (k - h) ≤ t + 1 := by
  have hc := family_source_history_bound Q c hQ.1 hQ.2.2 hs
  have hb := preceding_return_length_bound h q k Q t c hg hQ hreturn hguard hexit
  omega

/-- The actual next exit after every possible shortest return is outside the
entire signed-word doubling family, including its alternative digit realizations. -/
theorem three_return_no_family_source (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Lychrel196.Palindrome (Lychrel196.step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : Lychrel196.orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    ¬ FamilySource (quotientOrbit Q 4) := by
  intro hs
  exact three_return_no_doubling_prefix h q k Q hg hexit hn hk hQ hreturn
    (family_source_prefix _ hs)

theorem doubling_output_no_family_source (k c : Nat) (hk : 28 ≤ k)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c)) :
    ¬ FamilySource (quotientOrbit 17039 c) := by
  intro hs
  exact doubling_output_no_doubling_prefix k c hk hguard hexit (family_source_prefix _ hs)

theorem actual_eleven_additions (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    Lychrel196.orbit (source counts) 11 = (10 ^ (2 * width counts) - 1) * 17039 := by
  rw [decimal_orbit_eq, source_eleven_additions counts hne hpal, Nat.mul_comm]

theorem realization_actual_eleven_additions (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    Lychrel196.orbit ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) 11 =
      (10 ^ (2 * width counts) - 1) * 17039 := by
  rw [decimal_orbit_eq, realization_eleven_additions counts A hne hpal ha hd, Nat.mul_comm]

/-- Actual eleven-step return and a genuine next exit for every realization.
The new exit belongs to neither the whole Section 2 family nor, if its first
sum is nonpalindromic, any shortest three-addition guarded return. -/
theorem realization_nonrestart (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    let k := 2 * width counts
    ∃ c, 23 ≤ c ∧ c < 10 ^ k ∧
      (∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j)) ∧
      10 ^ k ≤ quotientStep (quotientOrbit 17039 c) ∧
      Lychrel196.orbit ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) (11 + c) =
        (10 ^ k - 1) * quotientOrbit 17039 c ∧
      ¬ FamilySource (quotientOrbit 17039 c) ∧
      (¬ Lychrel196.Palindrome (Lychrel196.step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
        ∀ l R, k < l → Guarded l R →
          Lychrel196.orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  dsimp only
  have hw := width_ge counts hne
  obtain ⟨c, hlo, hhi, hguard, hexit, hval, hprefix, hshort⟩ :=
    doubling_output_nonrestart (2 * width counts) (by omega)
  refine ⟨c, hlo, hhi, hguard, hexit, ?_, ?_, hshort⟩
  · rw [LychrelCertificates.orbit_add, realization_actual_eleven_additions counts A hne hpal ha hd]
    exact hval
  · intro hs
    exact hprefix (family_source_prefix _ hs)

theorem palindromic_source_nonrestart (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    let k := 2 * width counts
    ∃ c, 23 ≤ c ∧ c < 10 ^ k ∧
      (∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j)) ∧
      10 ^ k ≤ quotientStep (quotientOrbit 17039 c) ∧
      Lychrel196.orbit (source counts) (11 + c) = (10 ^ k - 1) * quotientOrbit 17039 c ∧
      ¬ FamilySource (quotientOrbit 17039 c) ∧
      (¬ Lychrel196.Palindrome (Lychrel196.step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
        ∀ l R, k < l → Guarded l R →
          Lychrel196.orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  have h := realization_nonrestart counts (sourceA counts) hne hpal (sourceA_bounded counts)
    (source_signed_differences counts hpal)
  change ∃ c, 23 ≤ c ∧ c < 10 ^ (2 * width counts) ∧
      (∀ j, j ≤ c → Guarded (2 * width counts) (quotientOrbit 17039 j)) ∧
      10 ^ (2 * width counts) ≤ quotientStep (quotientOrbit 17039 c) ∧
      Lychrel196.orbit ((10 ^ width counts - 1) * quotient counts) (11 + c) =
        (10 ^ (2 * width counts) - 1) * quotientOrbit 17039 c ∧
      ¬ FamilySource (quotientOrbit 17039 c) ∧ _ at h
  rw [← source_factorization] at h
  exact h

#print axioms constructed_family_source
#print axioms family_source_history_bound
#print axioms preceding_family_return_bound
#print axioms three_return_no_family_source
#print axioms doubling_output_no_family_source
#print axioms actual_eleven_additions
#print axioms realization_actual_eleven_additions
#print axioms realization_nonrestart
#print axioms palindromic_source_nonrestart

end PaperX07PalindromicSources

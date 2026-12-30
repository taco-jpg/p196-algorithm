import P196.Foundations.LychrelDigitSums
import P196.Direct196Overflow.Finite110

/-! The actual first-palindrome clock excludes a width15 ancestor at t-9.
This reuses the accepted finite110 certificate and the accepted all-time
numeric width bounds. No orbit block or finite search is recomputed.
SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourActualAgeCore

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false

/-- Every canonical t-9 ancestor of an actual next palindrome has width
at least28. The supplied canonical word is retained; no inverse choice,
extra age premise, or column-profile hypothesis is used. -/
theorem actual_nine_before_palindrome_width
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15 := by
  have ht : 110 ≤ t := by
    by_cases hEarly : t + 1 ≤ 110
    · exact False.elim
        (Direct196Overflow.Finite110.no_palindrome_through_110
          (t + 1) hEarly hpal)
    · omega
  obtain ⟨v, J, hv, hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 9)
  have hJK : J = K :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 (t - 9)) v J hv).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 (t - 9)) w K hw)
  rw [hJK] at hLower hUpper
  refine ⟨ht, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms actual_nine_before_palindrome_width


/-- The accepted time100 checkpoint has width47. Its existing iterated
pair representation and width monotonicity preserve this lower bound
at every later actual clock, on the supplied canonical word. -/
private theorem checkpoint_width_lower
    (n K : Nat) (w : Nat → Nat) (hn : 100 ≤ n)
    (hw : Canonical (orbit 196 n) w K) :
    47 ≤ K := by
  have htime : n = 100 + (n - 100) := by omega
  have horbit :
      orbit 196 n = orbit Agent124.Forward.N100 (n - 100) := by
    calc
      orbit 196 n = orbit 196 (100 + (n - 100)) :=
        congrArg (orbit 196) htime
      _ = orbit Agent124.Forward.N100 (n - 100) := by
        rw [LychrelCertificates.orbit_add, Agent124.Forward.orbit196_100]
  obtain ⟨v, hv, _⟩ := OverflowCarryNormalization.iterPairs_representation
    Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100
    47 (n - 100) Agent124.Forward.canonical100 (fun _ _ => rfl)
  have hv' : Canonical (orbit 196 n) v
      (OverflowCarryNormalization.iterPairs
        Agent124.Forward.q100 47 (n - 100)).1 := by
    rw [horbit]
    exact hv
  have hwidth :
      (OverflowCarryNormalization.iterPairs
        Agent124.Forward.q100 47 (n - 100)).1 = K :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 n) v
      (OverflowCarryNormalization.iterPairs
        Agent124.Forward.q100 47 (n - 100)).1 hv').symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 n) w K hw)
  have h := Agent124.Forward.iterPairs_width_ge
    Agent124.Forward.q100 47 (n - 100)
  rw [hwidth] at h
  exact h

/-- A stronger actual-history bound with exactly the original five
inputs. The old theorem and its complete result remain unchanged. -/
theorem actual_nine_before_palindrome_width47
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    47 ≤ K := by
  have ht := (actual_nine_before_palindrome_width t K w hpal hw).1
  exact checkpoint_width_lower (t - 9) K w (by omega) hw

#print axioms actual_nine_before_palindrome_width47

end Direct196Nongrowth.KFourUnitFourActualAgeCore

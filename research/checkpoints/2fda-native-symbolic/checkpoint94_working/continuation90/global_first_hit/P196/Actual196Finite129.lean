import P196.Direct196Overflow.Finite110

/-! Extend the existing finite110 boundary only by states111 through129.
The existing earlier nonpalindrome proof is imported unchanged. -/
namespace Actual196Finite129

open Lychrel196 Agent124.Forward Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The nineteen newly checked states start at actual time111.
Computing the time111 value does not repeat any earlier palindrome test. -/
theorem remaining_tail_checked :
    noPalindromeFor 19 (orbit N100 11) = true := by
  decide +kernel

/-- Reuse the complete finite110 result and append only the new tail. -/
theorem no_palindrome_through_129 (k : Nat) (hk : k ≤ 129) :
    ¬ Palindrome (orbit 196 k) := by
  by_cases hearly : k ≤ 110
  · exact Finite110.no_palindrome_through_110 k hearly
  have htail : ¬ Palindrome (orbit (orbit N100 11) (k - 111)) :=
    noPalindromeFor_sound 19 (orbit N100 11) remaining_tail_checked
      (k - 111) (by omega)
  have htime : k = 100 + (11 + (k - 111)) := by omega
  have horbit : orbit 196 k = orbit (orbit N100 11) (k - 111) := by
    calc
      orbit 196 k = orbit 196 (100 + (11 + (k - 111))) :=
        congrArg (orbit 196) htime
      _ = orbit N100 (11 + (k - 111)) := by
        rw [LychrelCertificates.orbit_add, Agent124.Forward.orbit196_100]
      _ = orbit (orbit N100 11) (k - 111) :=
        LychrelCertificates.orbit_add N100 11 (k - 111)
  intro hpal
  exact htail (horbit ▸ hpal)

#print axioms remaining_tail_checked
#print axioms no_palindrome_through_129
end Actual196Finite129

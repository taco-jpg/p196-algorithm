import P196.Agent124ForwardInvariant.Agent124Forward

/-! Close the finite guard boundary using only the already verified time100
checkpoint. The new Boolean check covers exactly times101 through110.
No earlier orbit block, inverse closure, or graph is recomputed. -/
namespace Direct196Overflow.Finite110
open Lychrel196 Agent124.Forward

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The ten states beginning one step after the existing N100 checkpoint
are nonpalindromic. The established orbit196_100 equality is not reduced
inside this finite check. -/
theorem tail_checked :
    noPalindromeFor 10 (step N100) = true := by
  decide +kernel

/-- Reuse the established bound through100 and append only the ten newly
checked actual states. This is a finite bound, not an all-time assertion. -/
theorem no_palindrome_through_110 (k : Nat) (hk : k ≤ 110) :
    ¬ Palindrome (orbit 196 k) := by
  by_cases hearly : k ≤ 100
  · exact Lychrel196.no_palindrome_through_100 k hearly
  have htail : ¬ Palindrome (orbit (step N100) (k - 101)) :=
    noPalindromeFor_sound 10 (step N100) tail_checked (k - 101) (by omega)
  rw [orbit_from_step] at htail
  have htime : k = 100 + ((k - 101) + 1) := by omega
  have horbit : orbit 196 k = orbit N100 ((k - 101) + 1) := by
    calc
      orbit 196 k = orbit 196 (100 + ((k - 101) + 1)) :=
        congrArg (orbit 196) htime
      _ = orbit N100 ((k - 101) + 1) := by
        rw [LychrelCertificates.orbit_add, Agent124.Forward.orbit196_100]
  intro hpal
  exact htail (horbit ▸ hpal)

#print axioms tail_checked
#print axioms no_palindrome_through_110

end Direct196Overflow.Finite110

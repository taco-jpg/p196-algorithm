import P196.Agent124ForwardInvariant.Agent124Forward

/-!
Only the five ordinary states after the already accepted time100 anchor
are new finite checks. The accepted first100 certificate is reused.
The final clock lemma discharges the t>=105 premise of the late
first-palindrome frontier; no infinite avoidance claim is made.
-/
namespace Direct196Overflow.FirstHitClock105

open Lychrel196

set_option autoImplicit false
set_option Elab.async false

/-- Five new finite offsets from the accepted exact ordinary time100 value. -/
theorem after_hundred_nonpal (j : Fin 5) :
    ¬ Palindrome (orbit Agent124.Forward.N100 (j.val + 1)) := by
  revert j
  decide +kernel

/-- Reuse the original first100 certificate and append exactly five states. -/
theorem no_palindrome_through_105 (k : Nat) (hk : k ≤ 105) :
    ¬ Palindrome (orbit 196 k) := by
  by_cases hsmall : k ≤ 100
  · exact Lychrel196.no_palindrome_through_100 k hsmall
  · have htime : k = 100 + ((k - 101) + 1) := by omega
    rw [htime,LychrelCertificates.orbit_add,Agent124.Forward.orbit196_100]
    exact after_hundred_nonpal ⟨k - 101,by omega⟩

/-- Any palindromic successor of the actual196 trajectory meets the
late source-clock threshold used by the exact A/B first-hit frontier. -/
theorem palindrome_successor_late (t : Nat)
    (hpal : Palindrome (orbit 196 (t + 1))) : 105 ≤ t := by
  by_cases hlate : 105 ≤ t
  · exact hlate
  · exact False.elim (no_palindrome_through_105 (t + 1) (by omega) hpal)

#print axioms after_hundred_nonpal
#print axioms no_palindrome_through_105
#print axioms palindrome_successor_late

end Direct196Overflow.FirstHitClock105

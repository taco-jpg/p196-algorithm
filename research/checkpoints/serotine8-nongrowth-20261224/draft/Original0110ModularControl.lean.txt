import P196.Agent2SaturatedProfile.TemplateStep
import P196.Foundations.LychrelDigitSums

/-!
# A complete original0110 control with the persistent modular constraints

INACTIVE SOURCE DRAFT: compilation and official same-object replay pending.

This ordinary integer reaches its first palindrome after exactly four
additions, with the complete carry clock 0,1,1,0. Every displayed state is
divisible by eleven and none is divisible by three. The source and first
successor words are explicit, including the central double-nine run.

It prevents the full original0110 language from being excluded using
only these two modular conditions. It makes no claim that this integer
belongs to the orbit of 196 or has an arbitrarily long preceding history.
-/

namespace Direct196Nongrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A fixed nonvacuous original0110 event survives simultaneous mod11
and nonzero mod3 constraints. The central run overlaps its reflection. -/
theorem original0110_modular_first_hit_control :
    (List.range 5).map (Lychrel196.orbit 464090) =
      [464090,554554,1010009,10010110,11111111] ∧
    (List.range 3).map (fun t =>
      Agent109.pairWord (Lychrel196.orbit 464090 t)) =
      [[4,15,4,4,15,4],
       [9,10,9,9,10,9],
       [10,0,1,0,1,0,10]] ∧
    (List.range 4).map (fun t =>
      (Agent109.norm (Agent109.pairWord (Lychrel196.orbit 464090 t)) 0).2) =
      [0,1,1,0] ∧
    (List.range 5).map (fun t => Lychrel196.orbit 464090 t % 11) =
      [0,0,0,0,0] ∧
    (List.range 5).map (fun t => Lychrel196.orbit 464090 t % 9) =
      [5,1,2,4,8] ∧
    (∀ t : Fin 5, Lychrel196.orbit 464090 t.val % 3 ≠ 0) ∧
    (∀ t : Fin 4, ¬ Lychrel196.Palindrome (Lychrel196.orbit 464090 t.val)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit 464090 4) := by
  decide +kernel

#print axioms original0110_modular_first_hit_control

end Direct196Nongrowth


import P196.Orbit196.Obstructions.ObservationSeparation.PrefixPalindromeMassObstruction

/-! Bounded exact arithmetic checkpoint; reusable iteration verification,
not a separate mathematical discovery. Endpoint data are checked by Lean. -/
namespace Orbit196N228Separation.Orbit602Checkpoints
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private theorem chunk105_155 :
    orbit 10 6848865996871408334989817180984428140686995688486 50 =
      84720287247484417510300098966384988839466978000410482437485169301747 := by
  decide +kernel

theorem checkpoint155_value :
    orbit 10 196 155 =
      84720287247484417510300098966384988839466978000410482437485169301747 := by
  calc
    orbit 10 196 155 = orbit 10 (orbit 10 196 105) 50 := orbit_add 10 196 105 50
    _ = 84720287247484417510300098966384988839466978000410482437485169301747 := by
      rw [Orbit196N228Separation.orbit105_value]
      exact chunk105_155

#print axioms checkpoint155_value
end Orbit196N228Separation.Orbit602Checkpoints

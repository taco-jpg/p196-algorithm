import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part155

/-! Bounded exact arithmetic checkpoint; reusable iteration verification,
not a separate mathematical discovery. Endpoint data are checked by Lean. -/
namespace Orbit196N228Separation.Orbit602Checkpoints
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private theorem chunk155_205 :
    orbit 10 84720287247484417510300098966384988839466978000410482437485169301747 50 =
      1634324919586433546813544029985104411617495253253495705124410490030346317655224686019512545 := by
  decide +kernel

theorem checkpoint205_value :
    orbit 10 196 205 =
      1634324919586433546813544029985104411617495253253495705124410490030346317655224686019512545 := by
  calc
    orbit 10 196 205 = orbit 10 (orbit 10 196 155) 50 := orbit_add 10 196 155 50
    _ = 1634324919586433546813544029985104411617495253253495705124410490030346317655224686019512545 := by
      rw [checkpoint155_value]
      exact chunk155_205

#print axioms checkpoint205_value
end Orbit196N228Separation.Orbit602Checkpoints

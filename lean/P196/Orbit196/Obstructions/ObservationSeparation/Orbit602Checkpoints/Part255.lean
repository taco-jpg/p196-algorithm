import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part205

/-! Bounded exact arithmetic checkpoint; reusable iteration verification,
not a separate mathematical discovery. Endpoint data are checked by Lean. -/
namespace Orbit196N228Separation.Orbit602Checkpoints
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private theorem chunk205_255 :
    orbit 10 1634324919586433546813544029985104411617495253253495705124410490030346317655224686019512545 50 =
      7987263284669348455017941492752744726067510063518259553444659518154600156517274462672941496115548330753833528986 := by
  decide +kernel

theorem checkpoint255_value :
    orbit 10 196 255 =
      7987263284669348455017941492752744726067510063518259553444659518154600156517274462672941496115548330753833528986 := by
  calc
    orbit 10 196 255 = orbit 10 (orbit 10 196 205) 50 := orbit_add 10 196 205 50
    _ = 7987263284669348455017941492752744726067510063518259553444659518154600156517274462672941496115548330753833528986 := by
      rw [checkpoint205_value]
      exact chunk205_255

#print axioms checkpoint255_value
end Orbit196N228Separation.Orbit602Checkpoints

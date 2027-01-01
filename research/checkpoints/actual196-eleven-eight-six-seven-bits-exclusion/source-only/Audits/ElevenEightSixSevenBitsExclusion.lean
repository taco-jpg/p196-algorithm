import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open Lychrel196 DecimalDigits SevenColumnProjection
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

example
    (t L w u : Nat) (d : Nat → Nat)
    (wBit : w<2) (uBit : u<2) (order : u≤w) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[11,8,6,7+9*w,9*u]) : False :=
  P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion.actual_eleven_eight_six_seven_bits_impossible t L w u d wBit uBit order room can word

#print axioms P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion.actual_eleven_eight_six_seven_bits_impossible

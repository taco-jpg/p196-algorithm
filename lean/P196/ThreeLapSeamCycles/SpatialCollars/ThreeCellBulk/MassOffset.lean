import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.Caps

/-! Exact right-cap digit-mass offset under the original physical clock.
This module defines the arithmetic interface; physical soundness is proved
separately from actual accepted transitions. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge

def rightMassOffset (t s : Nat) : Int :=
  let f := tableFrame (t%76)
  (lowIn t s:Int)-(highIn t s:Int)+(f.highIn:Int)+
    (f.lowHead0.headD 0:Int)+(f.highRight0.sum:Int)+
    (f.highLeft0.length:Int)*(highDigit t (s+2):Int)-
    (f.targetLeft.length:Int)*(cell (t+1) (s+2):Int)-
    (f.targetRight.sum:Int)

end N228SpatialThreeBulk

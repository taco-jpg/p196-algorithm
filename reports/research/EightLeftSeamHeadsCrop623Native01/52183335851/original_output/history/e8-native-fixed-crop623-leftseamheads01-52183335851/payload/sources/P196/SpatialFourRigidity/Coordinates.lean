import P196.SpatialFourRigidity.Defs
import P196.UniformTwoCap.Physical

/-! Exact coordinate declarations extracted from pending Physical.
This module depends on no local phase certificate. -/
namespace SpatialFourRigidity
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def column (Q : Nat → List Nat) (t c : Nat) : Nat :=
  coeff (edge228 Q t) (c-origin t)
theorem wave_congr {t u : Nat} (h : t%8=u%8) : wave t=wave u := by
  simp only [wave,h]

def reference (r t c : Nat) : Nat := wave (t+2*c+2*r)
#print axioms column
#print axioms wave_congr
#print axioms reference
end SpatialFourRigidity

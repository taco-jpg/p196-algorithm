import P196.UniformSixRelaxationProbe.StationaryActualBoundarySixteen


namespace UniformSixRelaxationProbe.StationaryActualBoundarySixteenAudit
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryNineOneBoundarySixteen
open StationaryActualBoundaryStrip
open Query22C0SecondPlacementHalfCycleExclusion (displacement_clock_remainder)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000


example
    (Q : Nat -> List Nat) (cap : First228 Q) (u : Nat)
    (clock : u%152=0) (width : origin u+3<(Q 0).length)
    (sixteen : Fields.column (edge228 Q) u (origin u)=16)
    (nine : Fields.column (edge228 Q) u (origin u+1)=9)
    (zero : Fields.column (edge228 Q) u (origin u+2)=0)
    (one : Fields.column (edge228 Q) (u+1) (origin u+3)=1)
    (three : Fields.column (edge228 Q) (u+3) (origin u+3)=3) : False := by
  exact StationaryActualBoundarySixteen.first228_clock_zero_sixteen_strip_impossible Q cap u clock width sixteen nine zero one three

#print axioms UniformSixRelaxationProbe.StationaryActualBoundarySixteen.first228_clock_zero_sixteen_strip_impossible
end UniformSixRelaxationProbe.StationaryActualBoundarySixteenAudit

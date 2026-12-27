import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam
import P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile

/-! Generic M14 third-lap transport. The existing public partial-sixth
proof is reused directly. The complete retained generic middle, including
both row12 modes and the full shifted seam, remains attached. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenMiddleSeam
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure FourteenThirdLapProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenMiddleProfile A L H
  retained : RetainedFourteenMiddleProfile A L H
  high255 : H 25 5=0
  high265 : H 26 5=L 26 4
  high266 : H 26 6=L 26 4
  coefficient256 : A 25 6+3*L 28 4=12
  inlet256 : L 25 6+L 26 4=1
  coefficient266 : A 26 6=5+4*L 28 4+9*L 26 4
  inlet265 : L 26 5=L 26 4
  mixed_inlet266 : L 26 4=0 → L 28 4=1 → L 26 6=0
  modes : Query22C0FourteenThirdLapProfile.FourteenLateModes
    (L 26 4) (L 28 4) (A 25 6) (L 25 6)
    (A 26 6) (L 26 6) (L 26 5)

theorem fourteen_third_lap_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : RetainedFourteenMiddleProfile A L H) :
    FourteenThirdLapProfile A L H := by
  have q := Query22C0FourteenThirdLapProfile.partial_profile_sixth_port_core r p.middle.third
  exact ⟨p.middle,p,q.high255,q.high265,q.high266,q.coefficient256,
    q.inlet256,q.coefficient266,q.inlet265,q.mixed_inlet266,q.modes⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile.fourteen_third_lap_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile

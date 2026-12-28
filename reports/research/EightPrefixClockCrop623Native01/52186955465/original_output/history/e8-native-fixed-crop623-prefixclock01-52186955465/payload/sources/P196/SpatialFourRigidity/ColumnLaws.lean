import P196.UniformTwoCap.Physical

/-! The exact local input of the existing moving-column argument.
This interface depends on physical coordinates, never on a LEFT or RIGHT
adapter, a cap constructor, or a complete First228 acceptance premise. -/
namespace SpatialFourRigidity.PhysicalCore
open MovingWall N76AssemblyMod11 N76CycleLift N228Construction
open N76UniformTwoCap N76PhysicalBridge

/-- These are exactly the bounded actual-carry data and local transition
used by the pending predecessor/cone proof. No global acceptance is a field. -/
structure ColumnLaws (Q : Nat → List Nat) (M : Nat) : Prop where
  width : WidthAtLeast Q M
  coefficient_bound : ∀ t i, coeff (edge228 Q t) i≤18
  low_bound : ∀ t i, lowCarry (edge228 Q t) i≤1
  high_bound : ∀ t i, highCarry (edge228 Q t) i≤1
  transition : ∀ t c, c<M → origin t+1≤c → origin (t+1)≤c →
    coeff (edge228 Q (t+1)) (c-origin (t+1)) =
      (coeff (edge228 Q t) (c-origin t)+lowCarry (edge228 Q t) (c-origin t))%10 +
      (coeff (edge228 Q t) (c-growth t-origin t)+
        highCarry (edge228 Q t) (c-growth t+1-origin t))%10

end SpatialFourRigidity.PhysicalCore

#print axioms SpatialFourRigidity.PhysicalCore.ColumnLaws
#print axioms SpatialFourRigidity.PhysicalCore.ColumnLaws.transition

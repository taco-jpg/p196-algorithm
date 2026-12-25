import P196.SpatialFourRigidity.Coordinates

/-! Direct-time, finite-horizon physical data for the spatial-four argument.
E contains arbitrary actual source/target moving-frame edges. No modulo-228
indexing or return premise is imposed. Source bounds and transitions are
required only before T; the final target row does not need a further edge.
This module defines the contract only and does not construct an inhabitant. -/
namespace SpatialFourRigidity.PeriodFree.Fields
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge

set_option Elab.async false

def column (E : Nat → MWEdge) (t c : Nat) : Nat :=
  coeff (E t) (c-origin t)

def inlet (E : Nat → MWEdge) (t c : Nat) : Nat :=
  lowCarry (E t) (c-origin t)

def high (E : Nat → MWEdge) (t c : Nat) : Nat :=
  highCarry (E t) (c-origin t)

structure Laws (E : Nat → MWEdge) (M T : Nat) : Prop where
  width : ∀ t, t<T → M≤(E t).J.length
  coefficient_bound : ∀ t, t<T → ∀ i, coeff (E t) i≤18
  low_bound : ∀ t, t<T → ∀ i, lowCarry (E t) i≤1
  high_bound : ∀ t, t<T → ∀ i, highCarry (E t) i≤1
  transition : ∀ t, t<T → ∀ c, c<M →
    origin t+1≤c → origin (t+1)≤c →
    coeff (E (t+1)) (c-origin (t+1)) =
      (coeff (E t) (c-origin t)+lowCarry (E t) (c-origin t))%10+
      (coeff (E t) (c-growth t-origin t)+
        highCarry (E t) (c-growth t+1-origin t))%10

#print axioms column
#print axioms Laws
#print axioms Laws.transition
end SpatialFourRigidity.PeriodFree.Fields

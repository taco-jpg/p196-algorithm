import CompactCanonicalLowCarry
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactCanonicalLowCarry
set_option autoImplicit false
set_option Elab.async false

example (q : Profile) (O M : Time → Fin 2)
    (h : CarryCompatible q O M) :
    CarryCompatible q O (canonicalBits q O) :=
  canonical_carry_compatible q O M h

example (q : Profile) (O : Time → Fin 2) :
    (∃ M : Time → Fin 2, CarryCompatible q O M) ↔
      CarryCompatible q O (canonicalBits q O) :=
  canonical_carry_iff q O

example (q : Profile) (O M : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (h : CarryCompatible q O M) :
    Link (predecessorProfile q O (canonicalBits q O))
      (predecessorColumn q O) q :=
  canonical_incoming_link q O M hhi h

#print Rec0Rotation.CompactCanonicalLowCarry.canonical_carry_compatible
#print axioms Rec0Rotation.CompactCanonicalLowCarry.canonical_carry_compatible
#print Rec0Rotation.CompactCanonicalLowCarry.canonical_carry_iff
#print axioms Rec0Rotation.CompactCanonicalLowCarry.canonical_incoming_link
#print Rec0Rotation.CompactCanonicalLowCarry.canonical_incoming_link
#print axioms Rec0Rotation.CompactCanonicalLowCarry.canonical_carry_iff

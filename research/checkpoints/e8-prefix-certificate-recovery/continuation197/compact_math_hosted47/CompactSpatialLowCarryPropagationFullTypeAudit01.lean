import CompactSpatialLowCarryPropagation

namespace Rec0Rotation.CompactSpatialLowCarryPropagationAudit
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactCanonicalLowCarry
open Rec0Rotation.CompactSpatialLowCarryPropagation
set_option autoImplicit false

example : ∀ (q : Profile) (O M N A B : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (i : Time) (hi : i.val%4=2),
predecessorColumn (predecessorProfile q O M) A i+9*(N i).val=
      predecessorColumn (predecessorProfile q O N) B i+9*(M i).val :=
  @Rec0Rotation.CompactSpatialLowCarryPropagation.growing_layer_balance

example : ∀ (q : Profile) (O M N : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (pM pN : Profile) (xM xN : Column)
    (hLM : Link pM xM (predecessorProfile q O M))
    (hLN : Link pN xN (predecessorProfile q O N))
    (i : Time) (hi : i.val%4=2),
xM i+9*(N i).val=xN i+9*(M i).val :=
  @Rec0Rotation.CompactSpatialLowCarryPropagation.growing_actual_balance

example : ∀ (q : Profile) (O M N : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (pM pN : Profile) (xM xN : Column)
    (hLM : Link pM xM (predecessorProfile q O M))
    (hLN : Link pN xN (predecessorProfile q O N))
    (i : Time) (hi : i.val%4=0) (hnext : xM (tick i)=xN (tick i)),
xM i+9*(N i).val=xN i+9*(M i).val :=
  @Rec0Rotation.CompactSpatialLowCarryPropagation.moving_actual_balance

example : ∀ (q : Profile) (O M A B : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (i : Time) (hi : i.val%4=2),
predecessorColumn (predecessorProfile q O M) A i+9*(canonicalBits q O i).val=
      predecessorColumn (predecessorProfile q O (canonicalBits q O)) B i+9*(M i).val :=
  @Rec0Rotation.CompactSpatialLowCarryPropagation.canonical_growing_balance

#check @Rec0Rotation.CompactSpatialLowCarryPropagation.growing_layer_balance
#print axioms Rec0Rotation.CompactSpatialLowCarryPropagation.growing_layer_balance
#check @Rec0Rotation.CompactSpatialLowCarryPropagation.growing_actual_balance
#print axioms Rec0Rotation.CompactSpatialLowCarryPropagation.growing_actual_balance
#check @Rec0Rotation.CompactSpatialLowCarryPropagation.moving_actual_balance
#print axioms Rec0Rotation.CompactSpatialLowCarryPropagation.moving_actual_balance
#check @Rec0Rotation.CompactSpatialLowCarryPropagation.canonical_growing_balance
#print axioms Rec0Rotation.CompactSpatialLowCarryPropagation.canonical_growing_balance
end Rec0Rotation.CompactSpatialLowCarryPropagationAudit

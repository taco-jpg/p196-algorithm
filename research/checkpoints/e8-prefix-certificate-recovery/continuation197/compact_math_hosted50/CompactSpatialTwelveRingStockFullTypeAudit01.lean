import CompactSpatialTwelveRingStock

open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveRingStock
set_option autoImplicit false

example : ∀ (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2),
    Rec0Rotation.CompactSpatialTwelveSecondExtension.outerProfile B C D E F M=
      ringProfile 2 ↔ Stock B C D E F M :=
  @second_ring_profile_iff

example : ∀ (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2),
    Stock B C D E F M →
    Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn B C D E F=ringColumn 2 ∧
    Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B C D E F=ringProfile 3 ∧
    capColumn (fun _ => 1) B=ringColumn 3 ∧
    centerProfile (fun _ => 1) B=ringProfile 0 :=
  @second_ring_matching

example : ∀ (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2),
    Stock B C D E F M →
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerProfile B C D E F M)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn B C D E F)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B C D E F) ∧
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B C D E F)
      (capColumn (fun _ => 1) B) (centerProfile (fun _ => 1) B) :=
  @second_ring_links

#check @second_ring_profile_iff
#check @second_ring_matching
#check @second_ring_links
#print axioms second_ring_profile_iff
#print axioms second_ring_matching
#print axioms second_ring_links

#check @Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_profile_iff
#print axioms Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_profile_iff
#check @Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_matching
#print axioms Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_matching
#check @Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_links
#print axioms Rec0Rotation.CompactSpatialTwelveRingStock.second_ring_links

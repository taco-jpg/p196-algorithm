import CompactSpatialTwelveSourceInverse
import CompactSpatialTwelveSecondNecessary

/-! The exact first-source iff joins two original incoming columns.
No profile is replaced independently of the supplied original Links. -/
namespace Rec0Rotation.CompactSpatialTwelveTwoIncoming
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveSourceInverse
open Rec0Rotation.CompactSpatialTwelveSecondNecessary
set_option autoImplicit false
set_option Elab.async false

theorem two_incoming_forced_data
    (E : Time → Fin 2) (inner outer : Profile) (innerColumn outerColumn : Column)
    (hinner : Link inner innerColumn (fullCenterProfile E))
    (houter : Link outer outerColumn inner) :
    firstWord E=(fun _ => 1) ∧
    ∀ j : TwelveBlock,
      (inner (atTime j 0)).lo=1 ∧ (inner (atTime j 2)).lo=1 ∧
      outerColumn (atTime j 0)=12 ∧ outerColumn (atTime j 1)=6 ∧
      outerColumn (atTime j 2)=12 ∧ outerColumn (atTime j 11)=6 ∧
      (outer (atTime j 0)).hi=1 ∧
      (outer (atTime j 0)).delay=2+(outer (atTime j 0)).lo ∧
      (outer (atTime j 11)).lo=0 ∧ (outer (atTime j 11)).hi=0 ∧
      (outer (atTime j 11)).delay=0 := by
  rcases (incoming_cap_iff E inner innerColumn).mp hinner with
    ⟨L,hp,_,_,hL,_,_⟩
  have ho : Link outer outerColumn (capProfile (firstWord E) (ninthWord E) L) := by
    simpa only [hp] using houter
  have hd := second_incoming_forced_data (firstWord E) (ninthWord E) L
    outer outerColumn ho
  refine ⟨hd.1,?_⟩
  intro j
  simpa only [hL] using hd.2 j

#print axioms two_incoming_forced_data
end Rec0Rotation.CompactSpatialTwelveTwoIncoming

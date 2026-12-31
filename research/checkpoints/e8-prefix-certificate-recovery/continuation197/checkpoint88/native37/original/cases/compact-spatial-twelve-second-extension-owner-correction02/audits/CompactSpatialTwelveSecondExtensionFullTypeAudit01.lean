import CompactSpatialTwelveSecondExtension
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveSecondExtension
set_option autoImplicit false
set_option Elab.async false

example (B C D E F : TwelveBlock → Fin 2)
    (M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :
    Link (outerProfile B C D E F M) (outerColumn B C D E F)
      (innerProfile B C D E F) :=
  second_extension_link B C D E F M hBD hEB h2 h6

example (B C D E F : TwelveBlock → Fin 2)
    (M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :
    ∀ i : Time,
      outerRow B C D E F i=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (outerColumn B C D E F i) (capRow (fun _ => 1) B i) ∧
      Valid i.val (outerProfile B C D E F M i) ∧
      compactOK i.val (outerProfile B C D E F M i) (outerRow B C D E F i)=true ∧
      compactStep i.val (outerProfile B C D E F M i) (outerRow B C D E F i)=
        outerRow B C D E F (tick i) ∧
      (outerRow B C D E F i).reverse=outerRow B C D E F i ∧
      (outerRow B C D E F i).length=4+terminalWidth i.val ∧
      (outerRow B C D E F i).all (fun x => decide (x≤18))=true ∧
      ((outerRow B C D E F i).drop 2).take (terminalWidth i.val)=terminalRow i.val :=
  second_extension_physical B C D E F M hBD hEB h2 h6

example (B C D E F : TwelveBlock → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val) :
    Link (outerProfile B C D E F (canonicalLow B)) (outerColumn B C D E F)
      (innerProfile B C D E F) ∧
    Link (innerProfile B C D E F) (capColumn (fun _ => 1) B)
      (centerProfile (fun _ => 1) B) ∧
    ∀ i : Time,
      Valid i.val (outerProfile B C D E F (canonicalLow B) i) ∧
      compactOK i.val (outerProfile B C D E F (canonicalLow B) i)
        (outerRow B C D E F i)=true ∧
      compactStep i.val (outerProfile B C D E F (canonicalLow B) i)
        (outerRow B C D E F i)=outerRow B C D E F (tick i) :=
  canonical_second_extension B C D E F hBD hEB

#print Rec0Rotation.CompactSpatialTwelveSecondExtension.second_extension_link
#print Rec0Rotation.CompactSpatialTwelveSecondExtension.second_extension_physical
#print Rec0Rotation.CompactSpatialTwelveSecondExtension.canonical_second_extension
#print axioms Rec0Rotation.CompactSpatialTwelveSecondExtension.second_extension_link
#print axioms Rec0Rotation.CompactSpatialTwelveSecondExtension.second_extension_physical
#print axioms Rec0Rotation.CompactSpatialTwelveSecondExtension.canonical_second_extension

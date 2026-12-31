import CompactSpatialTwelveThirdExtension
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveThirdExtension
set_option autoImplicit false
set_option Elab.async false

example (B F : TwelveBlock → Fin 2) (N : Time → Fin 2)
    (h4 : ∀ i, (phase i).val=4 → B (block i)=1 → F (block i)=0 → N i=0)
    (h6 : ∀ i, (phase i).val=6 → B (block i)=1 → F (block i)=1 → N i=1) :
    Link (thirdProfile B F N) (thirdColumn B F) (targetProfile B F) :=
  third_extension_link B F N h4 h6

example (B F : TwelveBlock → Fin 2) (N : Time → Fin 2)
    (h4 : ∀ i, (phase i).val=4 → B (block i)=1 → F (block i)=0 → N i=0)
    (h6 : ∀ i, (phase i).val=6 → B (block i)=1 → F (block i)=1 → N i=1) :
    ∀ i : Time,
      thirdRow B F i=Rec0Rotation.CompactSpatialTwelveExtension.frame (thirdColumn B F i)
        (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerRow B (fun _ => 1) (fun _ => 1) (fun _ => 0) F i) ∧
      Valid i.val (thirdProfile B F N i) ∧
      compactOK i.val (thirdProfile B F N i) (thirdRow B F i)=true ∧
      compactStep i.val (thirdProfile B F N i) (thirdRow B F i)=thirdRow B F (tick i) ∧
      (thirdRow B F i).reverse=thirdRow B F i ∧
      (thirdRow B F i).length=6+terminalWidth i.val ∧
      (thirdRow B F i).all (fun x => decide (x≤18))=true ∧
      ((thirdRow B F i).drop 3).take (terminalWidth i.val)=terminalRow i.val :=
  third_extension_physical B F N h4 h6

example (B F : TwelveBlock → Fin 2) :
    Link (thirdProfile B F (Rec0Rotation.CompactSpatialTwelveThirdExtension.canonicalLow B F)) (thirdColumn B F) (targetProfile B F) ∧
    Link (targetProfile B F)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn B (fun _ => 1) (fun _ => 1) (fun _ => 0) F)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B (fun _ => 1) (fun _ => 1) (fun _ => 0) F) ∧
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B (fun _ => 1) (fun _ => 1) (fun _ => 0) F)
      (capColumn (fun _ => 1) B) (centerProfile (fun _ => 1) B) ∧
    ∀ i : Time,
      Valid i.val (thirdProfile B F (Rec0Rotation.CompactSpatialTwelveThirdExtension.canonicalLow B F) i) ∧
      compactOK i.val (thirdProfile B F (Rec0Rotation.CompactSpatialTwelveThirdExtension.canonicalLow B F) i) (thirdRow B F i)=true ∧
      compactStep i.val (thirdProfile B F (Rec0Rotation.CompactSpatialTwelveThirdExtension.canonicalLow B F) i) (thirdRow B F i)=
        thirdRow B F (tick i) :=
  canonical_third_extension B F

#print Rec0Rotation.CompactSpatialTwelveThirdExtension.third_extension_link
#print Rec0Rotation.CompactSpatialTwelveThirdExtension.third_extension_physical
#print Rec0Rotation.CompactSpatialTwelveThirdExtension.canonical_third_extension
#print axioms Rec0Rotation.CompactSpatialTwelveThirdExtension.third_extension_link
#print axioms Rec0Rotation.CompactSpatialTwelveThirdExtension.third_extension_physical
#print axioms Rec0Rotation.CompactSpatialTwelveThirdExtension.canonical_third_extension

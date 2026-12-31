import CompactSpatialTwelveFourthExtension
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false

example (K R G J : TwelveBlock → Fin 2) (U : Time → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1)
    (h0 : ∀ i, (phase i).val=0 → (U i).val≤(K (block i)).val)
    (h2 : ∀ i, (phase i).val=2 → (R (block i)).val≤(U i).val)
    (h6 : ∀ i, (phase i).val=6 → (G (block i)).val≤(U i).val)
    (h8 : ∀ i, (phase i).val=8 → (G (block i)).val≤(U i).val)
    (h10 : ∀ i, (phase i).val=10 →
      J (nextBlock (block i))=1 → (G (block i)).val≤(U i).val) :
    Link (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J U) (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthColumn K R G J) (Rec0Rotation.CompactSpatialTwelveFourthExtension.targetProfile K R G) :=
  Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_link K R G J U hKR hKJ h0 h2 h6 h8 h10

example (K R G J : TwelveBlock → Fin 2) (U : Time → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1)
    (h0 : ∀ i, (phase i).val=0 → (U i).val≤(K (block i)).val)
    (h2 : ∀ i, (phase i).val=2 → (R (block i)).val≤(U i).val)
    (h6 : ∀ i, (phase i).val=6 → (G (block i)).val≤(U i).val)
    (h8 : ∀ i, (phase i).val=8 → (G (block i)).val≤(U i).val)
    (h10 : ∀ i, (phase i).val=10 →
      J (nextBlock (block i))=1 → (G (block i)).val≤(U i).val) :
    ∀ i : Time,
      Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i=Rec0Rotation.CompactSpatialTwelveExtension.frame (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthColumn K R G J i)
        (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdRow (fun _ => 0) (fun _ => 1) i) ∧
      Valid i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J U i) ∧
      compactOK i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J U i) (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i)=true ∧
      compactStep i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J U i) (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i)=Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J (tick i) ∧
      (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i).reverse=Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i ∧
      (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i).length=8+terminalWidth i.val ∧
      (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i).all (fun x => decide (x≤18))=true ∧
      ((Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i).drop 4).take (terminalWidth i.val)=terminalRow i.val :=
  Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_physical K R G J U hKR hKJ h0 h2 h6 h8 h10

example (K R G J : TwelveBlock → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1) :
    Link (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J (Rec0Rotation.CompactSpatialTwelveFourthExtension.canonicalLow R G)) (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthColumn K R G J)
      (Rec0Rotation.CompactSpatialTwelveFourthExtension.targetProfile K R G) ∧
    Link (Rec0Rotation.CompactSpatialTwelveFourthExtension.targetProfile K R G)
      (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdColumn (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveThirdExtension.targetProfile (fun _ => 0) (fun _ => 1)) ∧
    Link (Rec0Rotation.CompactSpatialTwelveThirdExtension.targetProfile (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1)) ∧
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (capColumn (fun _ => 1) (fun _ => 0)) (centerProfile (fun _ => 1) (fun _ => 0)) ∧
    ∀ i : Time,
      Valid i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J (Rec0Rotation.CompactSpatialTwelveFourthExtension.canonicalLow R G) i) ∧
      compactOK i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J (Rec0Rotation.CompactSpatialTwelveFourthExtension.canonicalLow R G) i)
        (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i)=true ∧
      compactStep i.val (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthProfile K R G J (Rec0Rotation.CompactSpatialTwelveFourthExtension.canonicalLow R G) i)
        (Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J i)=Rec0Rotation.CompactSpatialTwelveFourthExtension.fourthRow K R G J (tick i) :=
  Rec0Rotation.CompactSpatialTwelveFourthExtension.canonical_fourth_extension K R G J hKR hKJ

#print Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_link
#print Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_physical
#print Rec0Rotation.CompactSpatialTwelveFourthExtension.canonical_fourth_extension
#print axioms Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_link
#print axioms Rec0Rotation.CompactSpatialTwelveFourthExtension.fourth_extension_physical
#print axioms Rec0Rotation.CompactSpatialTwelveFourthExtension.canonical_fourth_extension

import CompactSpatialTwelveExtension
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false

example (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(L i).val)
    (h10 : ∀ i, (phase i).val=10 →
      (L i).val≤(A (nextBlock (block i))).val) :
    Link (capProfile A B L) (capColumn A B) (centerProfile A B) :=
  extension_link A B L h6 h10

example (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(L i).val)
    (h10 : ∀ i, (phase i).val=10 →
      (L i).val≤(A (nextBlock (block i))).val) :
    ∀ i : Time,
      Valid i.val (capProfile A B L i) ∧
      compactOK i.val (capProfile A B L i) (capRow A B i)=true ∧
      compactStep i.val (capProfile A B L i) (capRow A B i)=capRow A B (tick i) ∧
      (capRow A B i).reverse=capRow A B i ∧
      (capRow A B i).length=2+terminalWidth i.val ∧
      (capRow A B i).all (fun x => decide (x≤18))=true ∧
      ((capRow A B i).drop 1).take (terminalWidth i.val)=terminalRow i.val :=
  extension_physical A B L h6 h10

example (A B : TwelveBlock → Fin 2) :
    Link (capProfile A B (canonicalLow B)) (capColumn A B) (centerProfile A B) ∧
    ∀ i : Time,
      Valid i.val (capProfile A B (canonicalLow B) i) ∧
      compactOK i.val (capProfile A B (canonicalLow B) i) (capRow A B i)=true ∧
      compactStep i.val (capProfile A B (canonicalLow B) i) (capRow A B i)=
        capRow A B (tick i) :=
  canonical_extension A B

#print Rec0Rotation.CompactSpatialTwelveExtension.extension_link
#print Rec0Rotation.CompactSpatialTwelveExtension.extension_physical
#print Rec0Rotation.CompactSpatialTwelveExtension.canonical_extension
#print axioms Rec0Rotation.CompactSpatialTwelveExtension.extension_link
#print axioms Rec0Rotation.CompactSpatialTwelveExtension.extension_physical
#print axioms Rec0Rotation.CompactSpatialTwelveExtension.canonical_extension

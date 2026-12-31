import CompactPhysicalColumnExtension

namespace Rec0Rotation.CompactPhysicalColumnExtensionAudit
open Agent120.Neutral W20Spatial
set_option autoImplicit false

example : ∀ (t : Nat) (p q : Port) (x y : Nat) (C : List Nat)
    (hstep : Step t p x y q) (hok : compactOK t q C=true),
compactOK t p (Rec0Rotation.CompactSpatialTwelveExtension.frame x C)=true ∧
    compactStep t p (Rec0Rotation.CompactSpatialTwelveExtension.frame x C)=
      Rec0Rotation.CompactSpatialTwelveExtension.frame y (compactStep t q C) :=
  @Rec0Rotation.CompactPhysicalColumnExtension.step_frame

example : ∀ (p q : Profile) (x : Column) (C : Time → List Nat)
    (hlink : Link p x q)
    (hinner : ∀ i : Time,
      compactOK i.val (q i) (C i)=true ∧
      compactStep i.val (q i) (C i)=C (tick i)),
∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i) (C i))=true ∧
      compactStep i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i) (C i))=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (x (tick i)) (C (tick i)) :=
  @Rec0Rotation.CompactPhysicalColumnExtension.link_frame

example : ∀ (E : Time → Fin 2) (p : Profile) (x : Column)
    (hlink : Link p x
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))),
∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i)
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow i.val))=true ∧
      compactStep i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i)
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow i.val))=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (x (tick i))
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow (tick i).val) :=
  @Rec0Rotation.CompactPhysicalColumnExtension.terminal_family_extension

#check @Rec0Rotation.CompactPhysicalColumnExtension.step_frame
#print axioms Rec0Rotation.CompactPhysicalColumnExtension.step_frame
#check @Rec0Rotation.CompactPhysicalColumnExtension.link_frame
#print axioms Rec0Rotation.CompactPhysicalColumnExtension.link_frame
#check @Rec0Rotation.CompactPhysicalColumnExtension.terminal_family_extension
#print axioms Rec0Rotation.CompactPhysicalColumnExtension.terminal_family_extension
end Rec0Rotation.CompactPhysicalColumnExtensionAudit

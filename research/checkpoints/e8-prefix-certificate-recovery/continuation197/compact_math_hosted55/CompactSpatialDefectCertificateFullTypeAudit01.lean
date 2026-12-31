import CompactSpatialDefectCertificate
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialDefectCertificate
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) (p0 q0 : Port) (x0 y0 : Nat)
    (p q : Port) (x y : Nat) (h0 : Step t p0 x0 y0 q0) :
    Step t p x y q ↔ DefectStep t p0 q0 x0 y0 p q x y :=
  step_defect_iff t p0 q0 x0 y0 p q x y h0

example (u : Nat) (E : Time → Fin 2) (xs : List Column) :
    Joined xs (fun i : Time => donorPort u i.val) (terminalProfile E) ↔
    ∃ (P : Nat → Profile) (X : Nat → Column),
      DefectCap u xs.length E P X ∧ outwardColumns X xs.length=xs :=
  defect_cap_iff u E xs

example (u r : Nat) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) (h : DefectCap u r E P X) :
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows (outwardColumns X r)))=true :=
  defect_cap_cycle u r E P X h

example (u r : Nat) (hu : u≤19) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) (h : DefectCap u r E P X)
    (q : Nat) (hq : 240≤q) :
    0<val 10 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (outwardColumns X r) (0 : Time)))) ∧
    Lychrel 10 (val 10
      (template 0 q
        (replaceCore u periodicDonor
          (assembledRows (outwardColumns X r) (0 : Time))))) ∧
    wordIter 240 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (outwardColumns X r) (0 : Time)))) =
      template 0 (q+3)
        (replaceCore u periodicDonor
          (assembledRows (outwardColumns X r) (0 : Time))) :=
  defect_cap_seed u r hu E P X h q hq

#check @Rec0Rotation.CompactSpatialDefectCertificate.step_defect_iff
#print axioms Rec0Rotation.CompactSpatialDefectCertificate.step_defect_iff
#check @Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_iff
#print axioms Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_iff
#check @Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_cycle
#print axioms Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_cycle
#check @Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_seed
#print axioms Rec0Rotation.CompactSpatialDefectCertificate.defect_cap_seed

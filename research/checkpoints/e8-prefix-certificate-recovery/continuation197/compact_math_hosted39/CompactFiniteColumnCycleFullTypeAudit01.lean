import CompactFiniteColumnCycle

namespace Rec0Rotation.CompactFiniteColumnCycleAudit
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactFiniteColumnCycle
set_option autoImplicit false

example : ∀ (cs : List Column) (i : Time),
(assembledRows cs i).reverse=assembledRows cs i ∧
    (assembledRows cs i).length=2*cs.length+terminalWidth i.val ∧
    ((assembledRows cs i).drop cs.length).take (terminalWidth i.val)=
      terminalRow i.val :=
  @Rec0Rotation.CompactFiniteColumnCycle.assembled_geometry

example : ∀ (E : Time → Fin 2) (cs : List Column) (p : Profile)
    (h : Joined cs p
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))),
∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i) (assembledRows cs i)=true ∧
      compactStep i.val (p i) (assembledRows cs i)=assembledRows cs (tick i) :=
  @Rec0Rotation.CompactFiniteColumnCycle.joined_rows_physical

example : ∀ (u : Nat) (E : Time → Fin 2) (cs : List Column)
    (h : Joined cs (fun i => donorPort u i.val)
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))),
Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows cs))=true :=
  @Rec0Rotation.CompactFiniteColumnCycle.finite_cap_cycle

example : ∀ (u : Nat) (hu : u≤19) (E : Time → Fin 2) (cs : List Column)
    (h : Joined cs (fun i => donorPort u i.val)
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i)))
    (q : Nat) (hq : 240≤q),
0<val 10 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time)))) ∧
    Lychrel 10 (val 10 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time))))) ∧
    wordIter 240 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time)))) =
      template 0 (q+3)
        (replaceCore u periodicDonor (assembledRows cs (0 : Time))) :=
  @Rec0Rotation.CompactFiniteColumnCycle.finite_cap_seed

#check @Rec0Rotation.CompactFiniteColumnCycle.assembled_geometry
#print axioms Rec0Rotation.CompactFiniteColumnCycle.assembled_geometry
#check @Rec0Rotation.CompactFiniteColumnCycle.joined_rows_physical
#print axioms Rec0Rotation.CompactFiniteColumnCycle.joined_rows_physical
#check @Rec0Rotation.CompactFiniteColumnCycle.finite_cap_cycle
#print axioms Rec0Rotation.CompactFiniteColumnCycle.finite_cap_cycle
#check @Rec0Rotation.CompactFiniteColumnCycle.finite_cap_seed
#print axioms Rec0Rotation.CompactFiniteColumnCycle.finite_cap_seed
end Rec0Rotation.CompactFiniteColumnCycleAudit

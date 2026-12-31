import CompactDonorCarryRecurrence
namespace Rec0Rotation.CompactDonorCarryRecurrenceAudit
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactDonorCarryRecurrence
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Profile) (hq : ∀ i : Time, Valid i.val (q i))
    (p : Profile) (xs : List Column),
    Joined xs p q ↔
    ∃ cs : List CarryChoice, ArithmeticChain q cs ∧
      computedProfile q cs=p ∧ computedColumns q cs=xs :=
  @Rec0Rotation.CompactDonorCarryRecurrence.recurrence_iff

example : ∀ (u : Nat) (E : Time → Fin 2) (cs : List CarryChoice)
    (h : DonorCertificate u E cs),
    Joined (computedColumns (terminalProfile E) cs)
      (fun i : Time => donorPort u i.val) (terminalProfile E) ∧
    (computedColumns (terminalProfile E) cs).length=cs.length :=
  @Rec0Rotation.CompactDonorCarryRecurrence.certificate_chain

example : ∀ (u r : Nat) (E : Time → Fin 2),
    (∃ xs : List Column, xs.length=r ∧
      Joined xs (fun i : Time => donorPort u i.val) (terminalProfile E)) ↔
    ∃ cs : List CarryChoice, cs.length=r ∧ DonorCertificate u E cs :=
  @Rec0Rotation.CompactDonorCarryRecurrence.donor_cap_iff

example : ∀ (u : Nat) (E : Time → Fin 2) (cs : List CarryChoice)
    (h : DonorCertificate u E cs),
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows (computedColumns (terminalProfile E) cs)))=true :=
  @Rec0Rotation.CompactDonorCarryRecurrence.certificate_cycle

example : ∀ (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (cs : List CarryChoice) (h : DonorCertificate u E cs)
    (q : Nat) (hq : 240≤q),
    0<val 10 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time)))) ∧
    Lychrel 10 (val 10 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time))))) ∧
    wordIter 240 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time)))) =
      template 0 (q+3)
        (replaceCore u periodicDonor
          (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time))) :=
  @Rec0Rotation.CompactDonorCarryRecurrence.certificate_seed

#print Rec0Rotation.CompactDonorCarryRecurrence.recurrence_iff
#print axioms Rec0Rotation.CompactDonorCarryRecurrence.recurrence_iff
#print Rec0Rotation.CompactDonorCarryRecurrence.certificate_chain
#print axioms Rec0Rotation.CompactDonorCarryRecurrence.certificate_chain
#print Rec0Rotation.CompactDonorCarryRecurrence.donor_cap_iff
#print axioms Rec0Rotation.CompactDonorCarryRecurrence.donor_cap_iff
#print Rec0Rotation.CompactDonorCarryRecurrence.certificate_cycle
#print axioms Rec0Rotation.CompactDonorCarryRecurrence.certificate_cycle
#print Rec0Rotation.CompactDonorCarryRecurrence.certificate_seed
#print axioms Rec0Rotation.CompactDonorCarryRecurrence.certificate_seed
end Rec0Rotation.CompactDonorCarryRecurrenceAudit

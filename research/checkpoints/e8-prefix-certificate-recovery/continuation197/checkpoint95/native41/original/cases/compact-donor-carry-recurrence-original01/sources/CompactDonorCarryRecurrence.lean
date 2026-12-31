import CompactSpatialIncomingGroups
import CompactFiniteColumnCycle
import W20Spatial.Inverse

/-! Finite arithmetic certificates for the original Time240 donor cap.
Choices are ordered exterior to interior. A tail first computes its actual
target profile; its head then computes one complete predecessor column.
Each layer retains all sixty Fin16 group codes. The residual predicate
contains only their explicit arithmetic checks, with no supplied Link or
physical row trace. The final donor comparison is full Time240 Port equality. -/
namespace Rec0Rotation.CompactDonorCarryRecurrence
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
open Rec0Rotation.CompactFiniteColumnCycle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open Lean in
macro "donorRecurrenceObservedProfile" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.observed_profile)
open Lean in
macro "donorRecurrenceObservedChosen" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.observed_chosen)
open Lean in
macro "donorRecurrenceRecoverTime" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.at_recover)

/-- One layer retains all sixteen choices in each of its sixty groups. -/
abbrev CarryChoice := Group → Choice

/-- Exterior-to-interior choices are evaluated from the terminal tail. -/
def computedProfile (q : Profile) : List CarryChoice → Profile
  | [] => q
  | c::cs => predecessorProfile (computedProfile q cs) (chosenOdd c) (chosenLow c)

def computedColumns (q : Profile) : List CarryChoice → List Column
  | [] => []
  | c::cs => predecessorColumn (computedProfile q cs) (chosenOdd c) :: computedColumns q cs

/-- Every condition is an explicit arithmetic transfer residual. -/
def ArithmeticChain (q : Profile) : List CarryChoice → Prop
  | [] => True
  | c::cs => ArithmeticChain q cs ∧
      ∀ b : Group, GroupCompatible (computedProfile q cs) b (c b)

def terminalProfile (E : Time → Fin 2) : Profile :=
  fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i)

/-- The boundary equation is the full original Port equality at every time. -/
def DonorCertificate (u : Nat) (E : Time → Fin 2) (cs : List CarryChoice) : Prop :=
  ArithmeticChain (terminalProfile E) cs ∧
  ∀ i : Time, computedProfile (terminalProfile E) cs i=donorPort u i.val

private theorem terminal_valid (E : Time → Fin 2) :
    ∀ i : Time, Valid i.val (terminalProfile E i) := by
  have h := (Rec0Rotation.CompactSpatialTwelvePorts.terminal_profile_iff
    (terminalProfile E)).mpr ⟨E,fun _ => rfl⟩
  intro i
  exact (h i).1

private theorem columns_length (q : Profile) (cs : List CarryChoice) :
    (computedColumns q cs).length=cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [computedColumns,List.length_cons,ih]

private theorem chain_build (q : Profile)
    (hq : ∀ i : Time, Valid i.val (q i)) :
    ∀ cs : List CarryChoice, ArithmeticChain q cs →
      (∀ i : Time, Valid i.val (computedProfile q cs i)) ∧
      Joined (computedColumns q cs) (computedProfile q cs) q := by
  intro cs
  induction cs with
  | nil =>
      intro _
      exact ⟨hq,rfl⟩
  | cons c cs ih =>
      intro h
      have ht := ih h.1
      have hhi (i : Time) : (computedProfile q cs i).hi≤1 := (ht.1 i).2.1
      have hl := group_assignment_link (computedProfile q cs) hhi c h.2
      refine ⟨fun i => (hl i).1,?_⟩
      exact ⟨computedProfile q cs,hl,ht.2⟩

private theorem profile_matches (p q : Profile) (K : CarryChoice)
    (h : ∀ b : Group, GroupMatches p q b (K b)) :
    p=predecessorProfile q (chosenOdd K) (chosenLow K) := by
  funext i
  have ha := donorRecurrenceObservedProfile q (chosenOdd K) (chosenLow K)
    (groupOf i) (positionOf i)
  have hk := donorRecurrenceObservedChosen K (groupOf i)
  rw [hk] at ha
  have hb := ((h (groupOf i)).2 (positionOf i)).trans ha.symm
  have hr := donorRecurrenceRecoverTime i
  simpa only [hr] using hb

private theorem joined_recover (q : Profile)
    (hq : ∀ i : Time, Valid i.val (q i)) :
    ∀ (xs : List Column) (p : Profile), Joined xs p q →
      ∃ cs : List CarryChoice, ArithmeticChain q cs ∧
        computedProfile q cs=p ∧ computedColumns q cs=xs := by
  intro xs
  induction xs with
  | nil =>
      intro p h
      change p=q at h
      exact ⟨[],True.intro,h.symm,rfl⟩
  | cons x xs ih =>
      intro p h
      rcases h with ⟨m,hl,ht⟩
      rcases ih m ht with ⟨cs,hcs,hm,hxs⟩
      have hv := (chain_build q hq cs hcs).1
      have hhi (i : Time) : (m i).hi≤1 := by
        have hi : Valid i.val (m i) := by simpa only [hm] using hv i
        exact hi.2.1
      have hg := (prescribed_source_iff p m hhi).mp ⟨x,hl⟩
      let K : CarryChoice := fun b => Classical.choose (hg b)
      have hK (b : Group) : GroupMatches p m b (K b) :=
        Classical.choose_spec (hg b)
      have hc (b : Group) : GroupCompatible m b (K b) := (hK b).1
      have hp := profile_matches p m K hK
      have hl' : Link p (predecessorColumn m (chosenOdd K)) m := by
        simpa only [← hp] using group_assignment_link m hhi K hc
      have hx : predecessorColumn m (chosenOdd K)=x :=
        W20Spatial.link_unique p m (predecessorColumn m (chosenOdd K)) x hl' hl
      refine ⟨K::cs,⟨hcs,?_⟩,?_,?_⟩
      · simpa only [hm] using hc
      · simpa only [computedProfile,hm] using hp.symm
      · simp only [computedColumns,hm,hx,hxs]

/-- The finite parameters lose no actual SAME-profile column chain. -/
theorem recurrence_iff (q : Profile) (hq : ∀ i : Time, Valid i.val (q i))
    (p : Profile) (xs : List Column) :
    Joined xs p q ↔
    ∃ cs : List CarryChoice, ArithmeticChain q cs ∧
      computedProfile q cs=p ∧ computedColumns q cs=xs := by
  constructor
  · exact joined_recover q hq xs p
  · rintro ⟨cs,hc,hp,hxs⟩
    simpa only [hp,hxs] using (chain_build q hq cs hc).2

/-- A successful arithmetic certificate constructs the exact original cap. -/
theorem certificate_chain (u : Nat) (E : Time → Fin 2) (cs : List CarryChoice)
    (h : DonorCertificate u E cs) :
    Joined (computedColumns (terminalProfile E) cs)
      (fun i : Time => donorPort u i.val) (terminalProfile E) ∧
    (computedColumns (terminalProfile E) cs).length=cs.length := by
  have hp : computedProfile (terminalProfile E) cs=
      (fun i : Time => donorPort u i.val) := funext h.2
  have hc := (chain_build (terminalProfile E) (terminal_valid E) cs h.1).2
  exact ⟨by simpa only [hp] using hc,columns_length (terminalProfile E) cs⟩

/-- Exact depth-preserving equivalence, with the full Time240 donor boundary. -/
theorem donor_cap_iff (u r : Nat) (E : Time → Fin 2) :
    (∃ xs : List Column, xs.length=r ∧
      Joined xs (fun i : Time => donorPort u i.val) (terminalProfile E)) ↔
    ∃ cs : List CarryChoice, cs.length=r ∧ DonorCertificate u E cs := by
  constructor
  · rintro ⟨xs,hlen,hchain⟩
    rcases (recurrence_iff (terminalProfile E) (terminal_valid E)
      (fun i : Time => donorPort u i.val) xs).mp hchain with ⟨cs,hc,hp,hxs⟩
    refine ⟨cs,?_,hc,?_⟩
    · have hlen' := columns_length (terminalProfile E) cs
      rw [hxs] at hlen'
      exact hlen'.symm.trans hlen
    · intro i
      exact congrArg (fun p : Profile => p i) hp
  · rintro ⟨cs,hlen,hc⟩
    have h := certificate_chain u E cs hc
    exact ⟨computedColumns (terminalProfile E) cs,h.2.trans hlen,h.1⟩

/-- The finite arithmetic certificate yields the original three-lap checker. -/
theorem certificate_cycle (u : Nat) (E : Time → Fin 2) (cs : List CarryChoice)
    (h : DonorCertificate u E cs) :
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows (computedColumns (terminalProfile E) cs)))=true :=
  finite_cap_cycle u E (computedColumns (terminalProfile E) cs)
    (certificate_chain u E cs h).1

/-- The SAME computed finite cap supplies the accepted positive-seed interface. -/
theorem certificate_seed (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (cs : List CarryChoice) (h : DonorCertificate u E cs)
    (q : Nat) (hq : 240≤q) :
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
  finite_cap_seed u hu E (computedColumns (terminalProfile E) cs)
    (certificate_chain u E cs h).1 q hq

#print axioms recurrence_iff
#print axioms certificate_chain
#print axioms donor_cap_iff
#print axioms certificate_cycle
#print axioms certificate_seed
end Rec0Rotation.CompactDonorCarryRecurrence

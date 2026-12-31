import CompactPhysicalColumnExtension
import CompactArbitraryCycle
import CompactPeriodicHeadFootprint
import Lean.PrivateName

/-! Constructive physical assembly of a finite exterior-to-interior cap.
Every column, profile, and temporal successor belongs to one original
Time240 chain. The donor boundary is explicit in Joined. -/
namespace Rec0Rotation.CompactFiniteColumnCycle
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactSpatialTwelveInner
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def Joined : List Column → Profile → Profile → Prop
  | [],p,q => p=q
  | x::xs,p,q => ∃ m : Profile, Link p x m ∧ Joined xs m q

def assembledRows : List Column → Time → List Nat
  | [],i => terminalRow i.val
  | x::xs,i => Rec0Rotation.CompactSpatialTwelveExtension.frame
      (x i) (assembledRows xs i)

private def time240 (t : Nat) : Time := ⟨t%240,by omega⟩

def sampleLaps (R : Time → List Nat) (j : Nat) : List Nat :=
  R (time240 (80*j))

macro "finiteCapOriginalPeriodicRun" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.periodic_run))

/-- Every assembled row is symmetric, with the exact original middle slice. -/
theorem assembled_geometry (cs : List Column) (i : Time) :
    (assembledRows cs i).reverse=assembledRows cs i ∧
    (assembledRows cs i).length=2*cs.length+terminalWidth i.val ∧
    ((assembledRows cs i).drop cs.length).take (terminalWidth i.val)=
      terminalRow i.val := by
  induction cs with
  | nil =>
    obtain ⟨_,_,_,_,_,_,hr,hl,_⟩ := terminal_physical i.val
    refine ⟨hr,?_,?_⟩
    · simpa only [assembledRows,List.length_nil,Nat.mul_zero,Nat.zero_add] using hl
    · change ((terminalRow i.val).drop 0).take (terminalWidth i.val)=terminalRow i.val
      simp only [List.drop_zero,← hl,List.take_length]
  | cons x xs ih =>
    refine ⟨?_,?_,?_⟩
    · simp only [assembledRows,Rec0Rotation.CompactSpatialTwelveExtension.frame,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        ih.1,List.append_assoc]
    · simp only [assembledRows,Rec0Rotation.CompactSpatialTwelveExtension.frame,
        List.length_append,List.length_singleton,List.length_cons,List.length_nil,ih.2.1]
      omega
    · have hd : xs.length≤(assembledRows xs i).length := by
        rw [ih.2.1]
        omega
      have ht : terminalWidth i.val≤((assembledRows xs i).drop xs.length).length := by
        rw [List.length_drop,ih.2.1]
        omega
      change (((assembledRows xs i ++ [x i]).drop xs.length).take
        (terminalWidth i.val))=terminalRow i.val
      rw [List.drop_append_of_le_length hd,List.take_append_of_le_length ht]
      exact ih.2.2

/-- The SAME joined columns propagate the actual original flag and successor. -/
theorem joined_rows_physical (E : Time → Fin 2) (cs : List Column) (p : Profile)
    (h : Joined cs p
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))) :
    ∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i) (assembledRows cs i)=true ∧
      compactStep i.val (p i) (assembledRows cs i)=assembledRows cs (tick i) := by
  induction cs generalizing p with
  | nil =>
    change p=(fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i)) at h
    subst p
    simpa only [assembledRows] using
      (Rec0Rotation.CompactSpatialTwelvePorts.terminal_profile_iff
        (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))).mpr
          ⟨E,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨m,hx,hm⟩ := h
    have ht:=ih m hm
    have hw:=Rec0Rotation.CompactPhysicalColumnExtension.link_frame
      p m x (assembledRows xs) hx (fun i => ⟨(ht i).2.1,(ht i).2.2⟩)
    simpa only [assembledRows] using hw

private theorem run_from_trace (u : Nat) (R : Time → List Nat)
    (h : ∀ i : Time,
      compactOK i.val (donorPort u i.val) (R i)=true ∧
      compactStep i.val (donorPort u i.val) (R i)=R (tick i)) :
    ∀ n : Nat, n≤240 →
      compactRun u (R (0 : Time)) n=(R (time240 n),true) := by
  intro n
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro hn
    have hlt : n<240 := by omega
    let i : Time := ⟨n,hlt⟩
    have hi : time240 n=i := by
      apply Fin.ext
      change n%240=n
      omega
    have ht : tick i=time240 (n+1) := rfl
    have hp : compactRun u (R (0 : Time)) n=(R i,true) := by
      simpa only [hi] using ih (by omega)
    rw [compactRun,hp]
    change (compactStep i.val (donorPort u i.val) (R i),
      true && compactOK i.val (donorPort u i.val) (R i)) =
        (R (time240 (n+1)),true)
    apply Prod.ext
    · exact (h i).2.trans (congrArg R ht)
    · simpa only [(h i).1,Bool.true_and]

private theorem trace_cycle_check (u : Nat) (R : Time → List Nat)
    (h : ∀ i : Time,
      compactOK i.val (donorPort u i.val) (R i)=true ∧
      compactStep i.val (donorPort u i.val) (R i)=R (tick i)) :
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3 (sampleLaps R)=true := by
  apply (Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_iff u 3 (sampleLaps R)).mpr
  refine ⟨by omega,?_,?_⟩
  · rfl
  · intro j hj
    have hs:=run_from_trace u R h (80*j) (by omega)
    have he:=run_from_trace u R h (80*j+80) (by omega)
    have hp:=finiteCapOriginalPeriodicRun u j 80 (R (0 : Time))
    rw [hs,he] at hp
    have close (a : List Nat) (b : List Nat × Bool)
        (hb : (a,true)=(b.1,true && b.2)) : b=(a,true) := by
      cases b with
      | mk row flag =>
        simpa only [Bool.true_and] using hb.symm
    have hp' : compactRun u (R (time240 (80*j))) 80=
        (R (time240 (80*j+80)),true) :=
      close (R (time240 (80*j+80)))
        (compactRun u (R (time240 (80*j))) 80) hp
    have hadd : 80*j+80=80*(j+1) := by omega
    have hr : compactRun u (sampleLaps R j) 80=(sampleLaps R (j+1),true) := by
      simpa only [sampleLaps,hadd] using hp'
    exact ⟨congrArg Prod.snd hr,congrArg Prod.fst hr⟩

/-- An actual finite cap at the original donor yields the exact three-lap checker. -/
theorem finite_cap_cycle (u : Nat) (E : Time → Fin 2) (cs : List Column)
    (h : Joined cs (fun i => donorPort u i.val)
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))) :
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows cs))=true := by
  have hp:=joined_rows_physical E cs (fun i => donorPort u i.val) h
  exact trace_cycle_check u (assembledRows cs)
    (fun i => ⟨(hp i).2.1,(hp i).2.2⟩)

/-- Positive ordinary reverse-add seed at the accepted240-step reserve. -/
theorem finite_cap_seed (u : Nat) (hu : u≤19) (E : Time → Fin 2) (cs : List Column)
    (h : Joined cs (fun i => donorPort u i.val)
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i)))
    (q : Nat) (hq : 240≤q) :
    0<val 10 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time)))) ∧
    Lychrel 10 (val 10 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time))))) ∧
    wordIter 240 (template 0 q
      (replaceCore u periodicDonor (assembledRows cs (0 : Time)))) =
      template 0 (q+3)
        (replaceCore u periodicDonor (assembledRows cs (0 : Time))) := by
  exact Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_seed
    (u:=u) (k:=3) (F:=sampleLaps (assembledRows cs)) hu
    (finite_cap_cycle u E cs h) q hq

#print axioms assembled_geometry
#print axioms joined_rows_physical
#print axioms finite_cap_cycle
#print axioms finite_cap_seed
end Rec0Rotation.CompactFiniteColumnCycle

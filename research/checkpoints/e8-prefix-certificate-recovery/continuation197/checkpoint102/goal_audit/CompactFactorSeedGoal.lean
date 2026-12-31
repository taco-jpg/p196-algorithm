import CompactDonorCarryRecurrence
import P196.P8ReturnReachability.Bridge

/-! Goal audit for the SAME original donor-cap seed.
The original residue and orbit-intersection theorems are reused directly.
The finite-cap certificate and an actual ordinary intersection with 196
remain separate hypotheses. No certificate or intersection is supplied. -/
namespace Rec0Rotation.CompactFactorSeedGoal
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactDonorCarryRecurrence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def initialColumnMass (xs : List Column) : Nat :=
  (xs.map (fun x => x (0 : Time))).sum

private theorem assembled_initial_mass (xs : List Column) :
    (assembledRows xs (0 : Time)).sum=2*initialColumnMass xs+8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [assembledRows,Rec0Rotation.CompactSpatialTwelveExtension.frame,
        Agent2Exterior.sum_append,initialColumnMass,List.map_cons,
        List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
      omega

theorem assembled_seed_mod9 (q : Nat) (xs : List Column) :
    P8ReturnReachability.seed q (assembledRows xs (0 : Time))%9=
      (6+2*initialColumnMass xs)%9 := by
  rw [P8ReturnReachability.seed_mod9,assembled_initial_mass]
  omega

theorem assembled_seed_residue196_iff (q : Nat) (xs : List Column) :
    P8ReturnReachability.seed q (assembledRows xs (0 : Time))%9=196%9 ↔
      initialColumnMass xs%9=5 := by
  rw [assembled_seed_mod9]
  omega

theorem assembled_seed_intersection_requires_mass
    (q : Nat) (xs : List Column) (n t : Nat)
    (hjoin : Lychrel196.orbit
      (P8ReturnReachability.seed q (assembledRows xs (0 : Time))) n=
        Lychrel196.orbit 196 t) :
    initialColumnMass xs%3≠0 := by
  have hn := P8ReturnReachability.seed_not_dvd3_of_orbit_intersection
    q (assembledRows xs (0 : Time)) n t hjoin
  have hm := assembled_seed_mod9 q xs
  intro hz
  have hs : P8ReturnReachability.seed q (assembledRows xs (0 : Time))%3=0 := by
    omega
  exact hn (Nat.dvd_of_mod_eq_zero hs)

theorem factor32_certificate_intersection
    (E : Time → Fin 2) (cs : List CarryChoice)
    (hlen : cs.length=32) (hcert : DonorCertificate 0 E cs)
    (q n t : Nat)
    (hjoin : Lychrel196.orbit
      (P8ReturnReachability.seed q
        (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time))) n=
          Lychrel196.orbit 196 t) :
    (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time)).length=66 ∧
    initialColumnMass (computedColumns (terminalProfile E) cs)%3≠0 := by
  have hl : (computedColumns (terminalProfile E) cs).length=32 :=
    (certificate_chain 0 E cs hcert).2.trans hlen
  have hg := (assembled_geometry
    (computedColumns (terminalProfile E) cs) (0 : Time)).2.1
  rw [hl] at hg
  change (assembledRows (computedColumns (terminalProfile E) cs)
    (0 : Time)).length=66 at hg
  exact ⟨hg,assembled_seed_intersection_requires_mass q
    (computedColumns (terminalProfile E) cs) n t hjoin⟩

#print axioms assembled_seed_mod9
#print axioms assembled_seed_residue196_iff
#print axioms assembled_seed_intersection_requires_mass
#print axioms factor32_certificate_intersection
end Rec0Rotation.CompactFactorSeedGoal

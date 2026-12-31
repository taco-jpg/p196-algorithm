import CompactFactorSeedGoal

open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactDonorCarryRecurrence
open Rec0Rotation.CompactFactorSeedGoal
set_option autoImplicit false

example (q : Nat) (xs : List Column) :
    P8ReturnReachability.seed q (assembledRows xs (0 : Time))%9=
      (6+2*initialColumnMass xs)%9 :=
  assembled_seed_mod9 q xs

example (q : Nat) (xs : List Column) :
    P8ReturnReachability.seed q (assembledRows xs (0 : Time))%9=196%9 ↔
      initialColumnMass xs%9=5 :=
  assembled_seed_residue196_iff q xs

example (q : Nat) (xs : List Column) (n t : Nat)
    (hjoin : Lychrel196.orbit
      (P8ReturnReachability.seed q (assembledRows xs (0 : Time))) n=
        Lychrel196.orbit 196 t) :
    initialColumnMass xs%3≠0 :=
  assembled_seed_intersection_requires_mass q xs n t hjoin

example (E : Time → Fin 2) (cs : List CarryChoice)
    (hlen : cs.length=32) (hcert : DonorCertificate 0 E cs)
    (q n t : Nat)
    (hjoin : Lychrel196.orbit
      (P8ReturnReachability.seed q
        (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time))) n=
          Lychrel196.orbit 196 t) :
    (assembledRows (computedColumns (terminalProfile E) cs) (0 : Time)).length=66 ∧
    initialColumnMass (computedColumns (terminalProfile E) cs)%3≠0 :=
  factor32_certificate_intersection E cs hlen hcert q n t hjoin

#check @assembled_seed_mod9
#check @assembled_seed_residue196_iff
#check @assembled_seed_intersection_requires_mass
#check @factor32_certificate_intersection
#print axioms assembled_seed_mod9
#print axioms assembled_seed_residue196_iff
#print axioms assembled_seed_intersection_requires_mass
#print axioms factor32_certificate_intersection

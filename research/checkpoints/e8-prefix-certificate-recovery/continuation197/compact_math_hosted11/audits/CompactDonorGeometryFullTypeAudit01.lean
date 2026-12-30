import CompactDonorGeometry

open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactDonorGeometry
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example (i : Nat) (hi : i ≤ 8) :
    run periodicDonor i =
      rp (tile (phaseIter 0 i)) 4 ++ run [] i ++
        rp (tile (phaseIter 0 i)).reverse 4 :=
  periodicDonor_phase_factorization i hi

#print axioms Rec0Rotation.CompactDonorGeometry.periodicDonor_phase_factorization

example (i q p : Nat) (C : List Nat)
    (hi : i ≤ 8) (hp : p ≤ 80) :
    (liftedCompactRow i q p C).take (phasePrefix i q p).length =
        phasePrefix i q p ∧
      (liftedCompactRow i q p C).length =
        2*(phasePrefix i q p).length+C.length ∧
      ((liftedCompactRow i q p C).length+1)/2 -
        (phasePrefix i q p).length = (C.length+1)/2 :=
  copied_prefix_geometry i q p C hi hp

#print axioms Rec0Rotation.CompactDonorGeometry.copied_prefix_geometry

example (u : Nat) (C : List Nat)
    (hC : 0 < C.length) (t : Nat) :
    (compactRun u C t).1.length =
      if t%4=1 ∨ t%4=2 then C.length-1 else C.length :=
  compactRun_length_schedule u C hC t

#print axioms Rec0Rotation.CompactDonorGeometry.compactRun_length_schedule

example {u : Nat} {C : List Nat}
    (hu : u ≤ 19) (hflag : (compactRun u C 80).2 = true)
    (h0 : Bounded (replaceCore u periodicDonor C))
    (k i q : Nat) (hk : k < 10) (hi : i ≤ 8) :
    let p := place (k+1) i+u
    let D := coreOrbit u C (8*k+i)
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore u periodicDonor C))
    P.take (phasePrefix i q p).length = phasePrefix i q p ∧
      P.length = 2*(phasePrefix i q p).length+D.length ∧
      (P.length+1)/2-(phasePrefix i q p).length = (D.length+1)/2 :=
  compatible_epoch_geometry hu hflag h0 k i q hk hi

#print axioms Rec0Rotation.CompactDonorGeometry.compatible_epoch_geometry

example {u : Nat} {C E : List Nat}
    (hu : u ≤ 19) (hflag : (compactRun u C 80).2 = true)
    (hin : Lap E (replaceCore u periodicDonor C)) (hC : 0 < C.length)
    (k i q : Nat) (hk : k < 10) (hi : i ≤ 8) :
    let p := place (k+1) i+u
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore u periodicDonor C))
    P.take (phasePrefix i q p).length = phasePrefix i q p ∧
      (P.length+1)/2-(phasePrefix i q p).length ≤ (C.length+1)/2 :=
  compatible_epoch_depth_of_incoming_lap hu hflag hin hC k i q hk hi

#print axioms Rec0Rotation.CompactDonorGeometry.compatible_epoch_depth_of_incoming_lap

import P196.Boundaries.V3Junctions.BackwardCompatibility.InversePhaseZero
import P196.Boundaries.V3Junctions.NeutralPrefix.Compatibility

/-! The existing eight-splice neutral contract, with one actual predecessor.
This removes its four branch in the fixed one-tile junction format. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem neutral_predecessor_forces_nine (t : Nat) (J : Nat → List Nat)
    (P A : List Nat) (a : Nat)
    (ht : t%6=0) (hstart : J 0=A++[a,11,4,5])
    (hin : (norm 10 (A++[a]) (mwcU 10 (B (t+1)) (U (t+1)))).2=0)
    (hbP : ∀ v ∈ P, v≤18)
    (hpre : mwNextJ 10 (B t) (U t) P (V t) (C t)=
      U (t+1) ++ (J 0 ++ V (t+1)))
    (hb : ∀ i<8, ∀ v ∈ J i, v≤18)
    (hs : ∀ i<8,
      mwNextJ 10 (B (t+1+i)) (U (t+1+i)) (J i) (V (t+1+i)) (C (t+1+i))=
        U (t+1+i+1) ++ (J (i+1) ++ V (t+1+i+1))) :
    a=9 ∧ (norm 10 A (mwcU 10 (B (t+1)) (U (t+1)))).2=0 := by
  have hh := V3NeutralPrefix.neutral_prefix_compatibility (t+1) J A a
    (by omega) hstart hin hb hs
  refine ⟨?_,hh.2.1⟩
  rcases hh.1 with ha | ha
  · exfalso
    apply no_phase0_predecessor_41145 t P A ht hbP
    simpa only [hstart,ha] using hpre
  · exact ha

#print axioms neutral_predecessor_forces_nine
end V3BackwardCompatibility

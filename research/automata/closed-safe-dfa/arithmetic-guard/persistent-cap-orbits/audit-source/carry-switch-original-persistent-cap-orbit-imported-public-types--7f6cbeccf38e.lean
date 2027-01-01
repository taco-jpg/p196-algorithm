import P196.CarrySwitchOriginalPersistentCapOrbit

namespace N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit.ImportedPublicTypes

open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (halfWidth low)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false

example (c : Candidate) (k v : Nat) :
    FiniteRunCap c k v = (∃ hk : k<c.1.1.length, c.2 ⟨k,hk⟩=some v) := rfl

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (d : Candidate) (k v J : Nat)
    (hActual : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j d))
    (hStable : ∀ j : Nat,
      rank (iterate profileSuccessor j d)=rank d)
    (hCap : ∀ j : Nat, J≤j →
      FiniteRunCap (iterate profileSuccessor j d) k v)
    (hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →
      FiniteRunCap u k v → rank u≤rank d) :
    ∃ a p : Nat, 0<p ∧
      ∀ j : Nat, iterate profileSuccessor (a+p+j) d =
        iterate profileSuccessor (a+j) d :=
  actual_persistent_cap_orbit_repeats q L B threshold ha hLow
    d k v J hActual hStable hCap hMaximal

#print axioms N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit.actual_persistent_cap_orbit_repeats

end N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit.ImportedPublicTypes

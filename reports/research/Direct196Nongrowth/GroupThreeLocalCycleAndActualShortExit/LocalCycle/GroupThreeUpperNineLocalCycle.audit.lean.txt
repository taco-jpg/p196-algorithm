import P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle
set_option autoImplicit false
set_option Elab.async false
open P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle
example : Step cycle0 cycle1 ∧
  Step cycle1 cycle2 ∧
  Step cycle2 cycle3 ∧
  Step cycle3 cycle4 ∧
  Step cycle4 cycle5 ∧
  Step cycle5 cycle0 := cycle_valid
example (n : Nat) : Step (periodic n) (periodic (n+1)) := periodic_step n
example : chainValid seed cycle0 prefixMiddle = true := seed_path_valid
example : HasInfiniteRun seed := seed_has_infinite_local_run
example (length : Nat) :
    ∃ run : Nat → State, run 0 = seed ∧
      ∀ i, i < length → Step (run i) (run (i+1)) :=
  arbitrarily_long_seeded_run length
#print axioms cycle_valid
#print axioms periodic_step
#print axioms seed_path_valid
#print axioms seed_has_infinite_local_run
#print axioms arbitrarily_long_seeded_run

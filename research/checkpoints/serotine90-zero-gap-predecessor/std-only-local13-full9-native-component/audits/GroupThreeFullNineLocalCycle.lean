import P196.Direct196Nongrowth.GroupThreeFullNineLocalCycle
set_option autoImplicit false
set_option Elab.async false
open P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle
open P196.Direct196Nongrowth.GroupThreeFullNineLocalCycle
example (n : Nat) (previous current : State) (h : Step previous current) :
    FullStep (liftAt n previous) (liftAt (n+1) current) :=
  full_lift_step n previous current h
example : FullStep initialSix (atSeven seed) := full_seed6_to_seed7
example :
    ∃ run : Nat → FullState, run 0 = atSeven seed ∧
      (∀ n, FullStep (run n) (run (n+1))) ∧
      (∀ n, 2 ≤ n → (run n).d.q = 18) :=
  full_seed7_has_infinite_local_run
example :
    ∃ run : Nat → FullState, run 0 = initialSix ∧
      ∀ n, FullStep (run n) (run (n+1)) :=
  full_seed6_has_infinite_local_run
#print axioms full_lift_step
#print axioms full_seed6_to_seed7
#print axioms full_seed7_has_infinite_local_run
#print axioms full_seed6_has_infinite_local_run

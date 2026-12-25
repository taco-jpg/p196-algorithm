import P196.Direct196Overflow.AZeroAbsorbingHigh
open Agent107.FoldedTransducer Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e f' e' : State) (x y : Nat)
    (_ht : HighTrapped f e)
    (_hf : Transition f x f') (_he : Transition e y e')
    (_hfe : emit f x f'.high = y),
    x = 9 ∧ y = 9 ∧ HighTrapped f' e' :=
  @high_trapped_step

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (_hstart : HighTrapped (f 0) (e 0))
    (_hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i),
    HighTrapped (f n) (e n) :=
  @high_trapped_path

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (_hstart : HighTrapped (f 0) (e 0))
    (_hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i)
    (_hmeeting : (f n).low = (f 0).high), False :=
  @no_high_trapped_matching_path

#print axioms high_trapped_step
#print axioms high_trapped_path
#print axioms no_high_trapped_matching_path

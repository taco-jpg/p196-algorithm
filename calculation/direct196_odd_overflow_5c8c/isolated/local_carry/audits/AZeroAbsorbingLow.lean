import P196.Direct196Overflow.AZeroAbsorbingLow
open Agent107.FoldedTransducer Direct196Overflow.AZeroAbsorbingLow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e f' e' : State) (x y : Nat)
    (_ht : LowTrapped f e)
    (_hf : Transition f x f') (_he : Transition e y e')
    (_hfe : emit f x f'.high = y),
    x = 9 ∧ y = 9 ∧ LowTrapped f' e' :=
  @low_trapped_step

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (_hstart : LowTrapped (f 0) (e 0))
    (_hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i),
    LowTrapped (f n) (e n) :=
  @low_trapped_path

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (_hstart : LowTrapped (f 0) (e 0))
    (_hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i)
    (_hmeeting : (f n).low = (f 0).high), False :=
  @no_low_trapped_matching_path

#print axioms low_trapped_step
#print axioms low_trapped_path
#print axioms no_low_trapped_matching_path

import P196.Direct196Overflow.AZeroAbsorbingPair
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingPair
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e f' e' : State) (x y : Nat),
    Trapped f e →
    Transition f x f' → Transition e y e' →
    emit f x f'.high = y →
    x = 9 ∧ y = 9 ∧ emit e y e'.high = 0 ∧ Trapped f' e' :=
  Direct196Overflow.AZeroAbsorbingPair.trapped_step

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat),
    Trapped (f 0) (e 0) →
    (∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i) →
    Trapped (f n) (e n) :=
  Direct196Overflow.AZeroAbsorbingPair.trapped_path

example : ∀ (f e : Nat → State) (x y : Nat → Nat) (n : Nat),
    Trapped (f 0) (e 0) →
    (∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i) →
    (f n).low = (f 0).high → False :=
  Direct196Overflow.AZeroAbsorbingPair.no_finite_matching_path

#print axioms Direct196Overflow.AZeroAbsorbingPair.trapped_step
#print axioms Direct196Overflow.AZeroAbsorbingPair.trapped_path
#print axioms Direct196Overflow.AZeroAbsorbingPair.no_finite_matching_path

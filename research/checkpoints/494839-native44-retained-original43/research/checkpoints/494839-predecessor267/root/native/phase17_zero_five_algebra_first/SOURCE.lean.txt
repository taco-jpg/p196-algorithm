import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra

namespace W20ScalarT240.Terminal17ZeroFiveFuture
open ExceptionalPrefix Terminal76Boundary Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private instance (k r a : Nat) : Decidable (TripleProfile k r a) := by
  unfold TripleProfile SevenProfile
  infer_instance

theorem zero_row19 : ∀ r : Fin 19, ∀ a b : Fin 2,
    TripleProfile 0 r.val a.val → row19 0 r a b=[6,3,5] := by
  decide +kernel

theorem five_row19 : ∀ r : Fin 19, ∀ a b : Fin 2,
    TripleProfile 5 r.val a.val → row19 5 r a b=[6,3,5] := by
  decide +kernel

theorem zero_five_row19 (k r : Fin 19) (a b : Fin 2)
    (hk : k.val=0 ∨ k.val=5) (entry : TripleProfile k.val r.val a.val) :
    row19 k r a b=[6,3,5] := by
  rcases hk with hk | hk
  · have ek : k=(0 : Fin 19) := Fin.ext hk
    subst k
    exact zero_row19 r a b entry
  · have ek : k=(5 : Fin 19) := Fin.ext hk
    subst k
    exact five_row19 r a b entry

def middle20 (c : Fin 2) : List Nat :=
  (step 19 [6,3,5] c.val).take 3

def middle21 (c d : Fin 2) : List Nat :=
  (step 20 (middle20 c) d.val).take 2

def ZeroFiveRowsProfile (q19 q20 q21 : List Nat) (c u v : Nat) : Prop :=
  u=1 ∧ v=1 ∧ c=0 ∧ q19=[6,3,5] ∧ q20=[12,6,10] ∧ q21=[9,7]

private instance (q19 q20 q21 : List Nat) (c u v : Nat) :
    Decidable (ZeroFiveRowsProfile q19 q20 q21 c u v) := by
  unfold ZeroFiveRowsProfile
  infer_instance

theorem middle_future : ∀ c d u v : Fin 2,
    middle21 c d=[9,1+4*u.val+2*v.val] →
    ZeroFiveRowsProfile [6,3,5] (middle20 c) (middle21 c d)
      c.val u.val v.val := by
  decide +kernel

theorem zero_five_future (k r : Fin 19) (a b c d u v : Fin 2)
    (hk : k.val=0 ∨ k.val=5) (entry : TripleProfile k.val r.val a.val)
    (future : row21 k r a b c d=[9,1+4*u.val+2*v.val]) :
    ZeroFiveRowsProfile (row19 k r a b) (row20 k r a b c)
      (row21 k r a b c d) c.val u.val v.val := by
  have q19 := zero_five_row19 k r a b hk entry
  have later : middle21 c d=[9,1+4*u.val+2*v.val] := by
    simpa only [row21,row20,q19,middle21,middle20] using future
  have result := middle_future c d u v later
  simpa only [row21,row20,q19,middle21,middle20] using result

#print axioms zero_row19
#print axioms five_row19
#print axioms zero_five_row19
#print axioms middle_future
#print axioms zero_five_future
end W20ScalarT240.Terminal17ZeroFiveFuture

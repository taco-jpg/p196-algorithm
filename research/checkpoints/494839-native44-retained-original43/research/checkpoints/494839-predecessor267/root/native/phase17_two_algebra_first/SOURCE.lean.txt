import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra

/-! The k=2 attachment reuses the accepted TripleProfile. Only the short
row19 image cover and the phase19/20 connection to the global phase21
formula are certified here. No later head window is classified again. -/
namespace W20ScalarT240.Terminal17TwoFuture
open ExceptionalPrefix Terminal76Boundary Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Row19Cover (q : List Nat) : Prop :=
  q=[6,7,9] ∨ q=[6,7,10] ∨ q=[6,7,14] ∨ q=[6,7,15] ∨ q=[6,7,16]

private instance (q : List Nat) : Decidable (Row19Cover q) := by
  unfold Row19Cover
  infer_instance

private instance (k r a : Nat) : Decidable (TripleProfile k r a) := by
  unfold TripleProfile SevenProfile
  infer_instance

theorem two_row19_cover : ∀ r : Fin 19, ∀ a b : Fin 2,
    TripleProfile 2 r.val a.val → Row19Cover (row19 2 r a b) := by
  decide +kernel

def middle20 (z : Fin 19) (c : Fin 2) : List Nat :=
  (step 19 [6,7,z.val] c.val).take 3

def middle21 (z : Fin 19) (c d : Fin 2) : List Nat :=
  (step 20 (middle20 z c) d.val).take 2

def TwoRowsProfile (q19 q20 q21 : List Nat) (c d u v : Nat) : Prop :=
  u=1 ∧
  (((q19=[6,7,9] ∨ q19=[6,7,14]) ∧ c=1 ∧ d=0 ∧ v=0 ∧
      q20=[12,15,9] ∧ q21=[9,5]) ∨
    (q19=[6,7,10] ∧ c=1 ∧ v=1 ∧ q20=[12,15,1] ∧ q21=[9,7]) ∨
    (q19=[6,7,15] ∧ c=0 ∧ v=1 ∧ q20=[12,15,10] ∧ q21=[9,7]))

private instance (q19 q20 q21 : List Nat) (c d u v : Nat) :
    Decidable (TwoRowsProfile q19 q20 q21 c d u v) := by
  unfold TwoRowsProfile
  infer_instance

theorem middle_future : ∀ z : Fin 19, ∀ c d u v : Fin 2,
    z.val ∈ [9,10,14,15,16] →
    middle21 z c d=[9,1+4*u.val+2*v.val] →
    TwoRowsProfile [6,7,z.val] (middle20 z c) (middle21 z c d)
      c.val d.val u.val v.val := by
  decide +kernel

theorem two_future (r : Fin 19) (a b c d u v : Fin 2)
    (entry : TripleProfile 2 r.val a.val)
    (future : row21 2 r a b c d=[9,1+4*u.val+2*v.val]) :
    TwoRowsProfile (row19 2 r a b) (row20 2 r a b c) (row21 2 r a b c d)
      c.val d.val u.val v.val := by
  have cover := two_row19_cover r a b entry
  rcases cover with h9 | h10 | h14 | h15 | h16
  · have goal : middle21 9 c d=[9,1+4*u.val+2*v.val] := by
      simpa only [row21,row20,h9,middle21,middle20] using future
    have result := middle_future 9 c d u v (by decide) goal
    simpa only [row21,row20,h9,middle21,middle20] using result
  · have goal : middle21 10 c d=[9,1+4*u.val+2*v.val] := by
      simpa only [row21,row20,h10,middle21,middle20] using future
    have result := middle_future 10 c d u v (by decide) goal
    simpa only [row21,row20,h10,middle21,middle20] using result
  · have goal : middle21 14 c d=[9,1+4*u.val+2*v.val] := by
      simpa only [row21,row20,h14,middle21,middle20] using future
    have result := middle_future 14 c d u v (by decide) goal
    simpa only [row21,row20,h14,middle21,middle20] using result
  · have goal : middle21 15 c d=[9,1+4*u.val+2*v.val] := by
      simpa only [row21,row20,h15,middle21,middle20] using future
    have result := middle_future 15 c d u v (by decide) goal
    simpa only [row21,row20,h15,middle21,middle20] using result
  · have goal : middle21 16 c d=[9,1+4*u.val+2*v.val] := by
      simpa only [row21,row20,h16,middle21,middle20] using future
    have result := middle_future 16 c d u v (by decide) goal
    simpa only [row21,row20,h16,middle21,middle20] using result

#print axioms two_row19_cover
#print axioms middle_future
#print axioms two_future
end W20ScalarT240.Terminal17TwoFuture

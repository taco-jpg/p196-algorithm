import P196.OriginalMotifScalarThreeWindowObstruction
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarThreeWindowObstruction
set_option autoImplicit false
set_option Elab.async false

example (f : Nat → Nat)
    (hwin : ∀ t, f t+f (t+1)+f (t+2)=1) :
    ∃ b, b<3 ∧ ∀ t, f (t+b)=(if t%3=2 then 1 else 0) :=
  three_window_phase f hwin

example (S p : Nat) (hS : 0<S) (hp : 0<p)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<p → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0)
    (hclock : ∀ t, t<p →
      g t+g ((t+1)%p)+g ((t+2)%p)=1) : False :=
  scalar_legal_return_not_three_windows S p hS hp x y d g h hx hy hd hclock

#print axioms P196.OriginalMotifScalarThreeWindowObstruction.three_window_phase
#print axioms P196.OriginalMotifScalarThreeWindowObstruction.scalar_legal_return_not_three_windows

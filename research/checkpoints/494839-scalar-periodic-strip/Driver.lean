import P196.OriginalMotifScalarPeriodicStrip
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarPeriodicStrip
set_option autoImplicit false
set_option Elab.async false

example : ∀ (S p : Nat) (hS : 0<S) (hp : 0<p)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<p → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0),
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let q := fun t => columnSum (e t) (W t)
    let G := fun t => g (t%p)
    let delta := fun t => d (t%p)
    ∃ A B L H D : Nat → Nat → Nat,
      (∀ i t,
        A i t=e (t%p) i ∧
        B i t=e (t%p) (W (t%p)-1-i) ∧
        L i t=carry (q (t%p)) i ∧
        H i t=carry (q (t%p)) (W (t%p)-i) ∧
        D i t=(if i=0 then 1 else output (q (t%p)) (W (t%p)-i))) ∧
      (∀ i, i≤S → ∀ t,
        A i (t+p)=A i t ∧ B i (t+p)=B i t ∧
        L i (t+p)=L i t ∧ H i (t+p)=H i t ∧ D i (t+p)=D i t) ∧
      (∀ t, A S t=delta t ∧ B S t=delta t ∧
        L S t=(if delta t=6 then 1 else 0) ∧
        H S t=(if delta t=6 then 1 else 0) ∧
        (G t=1 → D S t=delta (t+1))) ∧
      (∀ t, L 0 t=0 ∧ H 0 t=G t ∧ D 0 t=1) ∧
      (∀ i, i<S → ∀ t, A i t<10 ∧ B i t<10 ∧
        L i t≤1 ∧ H i t≤1 ∧ L (i+1) t≤1 ∧
        H (i+1) t≤1 ∧ D i t<10 ∧ D (i+1) t<10 ∧
        L (i+1) t=(A i t+B i t+L i t)/10 ∧
        H i t=(A i t+B i t+H (i+1) t)/10 ∧
        A i (t+1)=(A i t+B i t+L i t)%10 ∧
        D (i+1) t=(A i t+B i t+H (i+1) t)%10 ∧
        B i (t+1)=(if G t=1 then D i t else D (i+1) t)) :=
  @P196.OriginalMotifScalarPeriodicStrip.scalar_legal_finite_return_periodic_strip

#print axioms P196.OriginalMotifScalarPeriodicStrip.scalar_legal_finite_return_periodic_strip

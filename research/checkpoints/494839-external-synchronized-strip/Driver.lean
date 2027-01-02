import P196.OriginalMotifScalarSynchronizedStrip
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSynchronizedStrip
set_option autoImplicit false
#check (packed_strip_cell : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (i : Nat) (hi : i≤S),
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let q := fun t => columnSum (e t) (W t)
    let A := fun t => e t i
    let B := fun t => e t (W t-1-i)
    let L := fun t => carry (q t) i
    let H := fun t => carry (q t) (W t-i)
    let Ln := fun t => carry (q t) (i+1)
    let Hn := fun t => carry (q t) (W t-(i+1))
    let D := fun t => if i=0 then 1 else output (q t) (W t-i)
    let Dn := fun t => if i+1=0 then 1 else output (q t) (W t-(i+1))
    (∀ t, A t<10 ∧ B t<10 ∧ L t≤1 ∧ H t≤1 ∧
      Ln t≤1 ∧ Hn t≤1 ∧ D t<10 ∧ Dn t<10) ∧
    (∀ t, Ln t=(A t+B t+L t)/10 ∧
      H t=(A t+B t+Hn t)/10 ∧
      A (t+1)=(A t+B t+L t)%10 ∧
      Dn t=(A t+B t+Hn t)%10 ∧
      B (t+1)=(if g t=1 then D t else Dn t)))
#check (packed_synchronized_strip : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)),
    ∃ A B L H D : Nat → Nat → Nat,
      (∀ t, A S t=d t ∧ B S t=d t ∧
        L S t=(if d t=6 then 1 else 0) ∧
        H S t=(if d t=6 then 1 else 0) ∧
        (g t=1 → D S t=d (t+1))) ∧
      (∀ t, L 0 t=0 ∧ H 0 t=g t ∧ D 0 t=1) ∧
      (∀ i, i<S → ∀ t, A i t<10 ∧ B i t<10 ∧
        L i t≤1 ∧ H i t≤1 ∧ L (i+1) t≤1 ∧
        H (i+1) t≤1 ∧ D i t<10 ∧ D (i+1) t<10 ∧
        L (i+1) t=(A i t+B i t+L i t)/10 ∧
        H i t=(A i t+B i t+H (i+1) t)/10 ∧
        A i (t+1)=(A i t+B i t+L i t)%10 ∧
        D (i+1) t=(A i t+B i t+H (i+1) t)%10 ∧
        B i (t+1)=(if g t=1 then D i t else D (i+1) t)))

#print axioms packed_strip_cell
#print axioms packed_synchronized_strip

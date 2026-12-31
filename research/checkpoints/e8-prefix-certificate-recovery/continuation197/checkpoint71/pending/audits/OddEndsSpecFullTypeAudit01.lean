import OddEndsSpec
open Agent120.Neutral W20Spatial
set_option autoImplicit false

example : OddReturn.pull = (fun (t d : Nat) => if t % 4 = 0 then [d] else []) := rfl
example : OddReturn.push = (fun (t d : Nat) => if t % 4 = 2 then [d] else []) := rfl
example : ∀ i : W20Spatial.Time, (OddReturn.prev i).val = (i.val+239)%240 :=
  fun _ => rfl
example : OddReturn.center = (fun (p : Profile) (i : Time) =>
    if i.val%4 = 0 then [(p i).delay + 10*(p i).hi - (p i).lo]
    else if i.val%4 = 3 then [2*(p (OddReturn.prev i)).delay]
    else []) := rfl
example : OddReturn.payload = (fun (t : Nat) (a : Port) (X : List Nat) =>
    ((norm 10 X a.lo).1 ++ OddReturn.push t a.delay).drop
      (OddReturn.pull t a.delay).length) := rfl
example : OddReturn.EndAt = (fun (t : Nat) (a : Port) (X Y : List Nat) =>
    Valid t a ∧
    X.length = (if t%4 = 0 ∨ t%4 = 3 then 1 else 0) ∧
    (∀ x ∈ X, x ≤ 18 ∧ x%2 = 0) ∧
    (norm 10 X a.lo).2 = a.hi ∧
    (norm 10 X a.lo).1 ++ OddReturn.push t a.delay =
      OddReturn.pull t a.delay ++ OddReturn.payload t a X ∧
    pairs (OddReturn.payload t a X) = Y) := rfl
example : OddReturn.Closes = (fun (p : Profile) (C : Time → List Nat) =>
    ∀ i, OddReturn.EndAt i.val (p i) (C i) (C (tick i))) := rfl
example : OddReturn.Ends = (fun p : Profile => OddReturn.Closes p (OddReturn.center p)) := rfl

#print axioms OddReturn.pull
#print axioms OddReturn.push
#print axioms OddReturn.prev
#print axioms OddReturn.center
#print axioms OddReturn.payload
#print axioms OddReturn.EndAt
#print axioms OddReturn.Closes
#print axioms OddReturn.Ends

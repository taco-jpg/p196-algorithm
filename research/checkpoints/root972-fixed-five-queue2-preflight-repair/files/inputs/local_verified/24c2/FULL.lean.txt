import P196.Direct196Overflow.EighthBoundaryLift
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
set_option autoImplicit false

example : lowCarry = (fun (w : List Nat) (i : Nat) =>
    carry (fun j => w.getD j 0) i) := rfl
example : inferredGrowth = (fun (w v : List Nat) =>
    if w.getD 0 0=9 then (if v.getD 0 0=10 then 1 else 0)
    else if 10≤w.getD 0 0 then 1 else 0) := rfl
example : seventhImage = (fun (w v : List Nat) (h : Nat) =>
    if inferredGrowth w v=1 then
      (w.getD 6 0+lowCarry w 6)%10+
        (w.getD 5 0+(w.getD 6 0+h)/10)%10
    else (w.getD 6 0+lowCarry w 6)%10+(w.getD 6 0+h)%10) := rfl
example : eighthImage = (fun (w v : List Nat) (x h k : Nat) =>
    if inferredGrowth w v=1 then
      (x+lowCarry w 7)%10+(w.getD 6 0+h)%10
    else (x+lowCarry w 7)%10+(x+k)%10) := rfl
example : liftCandidates = (fun (w v : List Nat) (allowed : List Nat) =>
    (List.range 19).flatMap fun x =>
      (List.range 2).flatMap fun h =>
        if (List.range 2).any (fun k =>
          decide ((x+k)/10=h ∧ seventhImage w v h=v.getD 6 0 ∧
            eighthImage w v x h k ∈ allowed))
        then [(x,h)] else []) := rfl

example (n m : Nat) (q r : Nat → Nat)
    (room : 8≤n) (ad : Admissible n q)
    (width : nextWidth q n=m)
    (maps : ∀ i,i<m → nextColumns q n i=r i) :
    inferredGrowth (wordPrefix q 7) (wordPrefix r 7)=carry q n :=
  inferredGrowth_actual n m q r room ad width maps
example (n m : Nat) (q r : Nat → Nat) (allowed : List Nat)
    (room : 8≤n) (ad : Admissible n q)
    (width : nextWidth q n=m)
    (maps : ∀ i,i<m → nextColumns q n i=r i)
    (permitted : r 7 ∈ allowed) :
    (q 7,carry q (n-7)) ∈
      liftCandidates (wordPrefix q 7) (wordPrefix r 7) allowed :=
  actual_eighth_lift n m q r allowed room ad width maps permitted

#print axioms Direct196Overflow.EighthBoundaryLift.lowCarry
#print axioms Direct196Overflow.EighthBoundaryLift.inferredGrowth
#print axioms Direct196Overflow.EighthBoundaryLift.seventhImage
#print axioms Direct196Overflow.EighthBoundaryLift.eighthImage
#print axioms Direct196Overflow.EighthBoundaryLift.liftCandidates
#print axioms Direct196Overflow.EighthBoundaryLift.inferredGrowth_actual
#print axioms Direct196Overflow.EighthBoundaryLift.actual_eighth_lift

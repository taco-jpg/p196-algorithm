import P196.Direct196Overflow.EighthBoundaryTrace
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false

example : propagate = (fun words allowed => match words with
  | [] => allowed
  | [_] => allowed
  | w :: v :: rest =>
      (liftCandidates w v (propagate (v :: rest) allowed)).map Prod.fst) := by
  funext words allowed
  cases words with
  | nil => rfl
  | cons w rest => cases rest <;> rfl

example : PhysicalTrace = (fun n q words z => match words with
  | [] => q = z
  | w :: rest =>
      8 ≤ n ∧ Admissible n q ∧
      ∃ (m : Nat) (r : Nat → Nat),
        nextWidth q n = m ∧
        (∀ i, i < m → nextColumns q n i = r i) ∧
        wordPrefix r 7 = w ∧ PhysicalTrace m r rest z) := by
  funext n q words z
  cases words <;> rfl

example
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z)
    (allowed : List Nat) (permitted : z 7 ∈ allowed) :
    q 7 ∈ propagate (wordPrefix q 7 :: words) allowed :=
  physical_trace_survives n q words z trace allowed permitted

example
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z)
    (allowed : List Nat) (permitted : z 7 ∈ allowed)
    (empty : propagate (wordPrefix q 7 :: words) allowed = []) : False :=
  physical_trace_empty_impossible n q words z trace allowed permitted empty

example
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z) (lastBound : z 7 ≤ 18)
    (empty : propagate (wordPrefix q 7 :: words) (List.range 19) = []) :
    False :=
  physical_trace_unrestricted_empty_impossible n q words z trace lastBound empty

example
    (n0 n1 n2 n3 : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (room0 : 8 ≤ n0) (ad0 : Admissible n0 q0)
    (width0 : nextWidth q0 n0 = n1)
    (maps0 : ∀ i, i < n1 → nextColumns q0 n0 i = q1 i)
    (room1 : 8 ≤ n1) (ad1 : Admissible n1 q1)
    (width1 : nextWidth q1 n1 = n2)
    (maps1 : ∀ i, i < n2 → nextColumns q1 n1 i = q2 i)
    (room2 : 8 ≤ n2) (ad2 : Admissible n2 q2)
    (width2 : nextWidth q2 n2 = n3)
    (maps2 : ∀ i, i < n3 → nextColumns q2 n2 i = q3 i)
    (lastBound : q3 7 ≤ 18)
    (empty : propagate
      [wordPrefix q0 7, wordPrefix q1 7, wordPrefix q2 7, wordPrefix q3 7]
      (List.range 19) = []) : False :=
  three_step_empty_impossible n0 n1 n2 n3 q0 q1 q2 q3 room0 ad0 width0 maps0 room1 ad1 width1 maps1 room2 ad2 width2 maps2 lastBound empty

#print axioms Direct196Overflow.EighthBoundaryTrace.propagate
#print axioms Direct196Overflow.EighthBoundaryTrace.PhysicalTrace
#print axioms Direct196Overflow.EighthBoundaryTrace.physical_trace_survives
#print axioms Direct196Overflow.EighthBoundaryTrace.physical_trace_empty_impossible
#print axioms Direct196Overflow.EighthBoundaryTrace.physical_trace_unrestricted_empty_impossible
#print axioms Direct196Overflow.EighthBoundaryTrace.three_step_empty_impossible

import P196.Direct196Overflow.EighthBoundaryLift

/-!
SOURCE_ONLY_UNCOMPILED.
Composition of the actual eighth-boundary necessary condition over a supplied
physical trace. Rows, widths and pointwise original maps remain attached to
the SAME successive witnesses. No inverse enumeration or graph closure is
assumed. The terminal high carry remains deliberately projected away.
-/
namespace Direct196Overflow.EighthBoundaryTrace
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Chronological heads, with the final eighth coordinate restricted by
allowed. Repeated projected coordinates are harmless. -/
def propagate : List (List Nat) → List Nat → List Nat
  | [], allowed => allowed
  | [_], allowed => allowed
  | w :: v :: rest, allowed =>
      (liftCandidates w v (propagate (v :: rest) allowed)).map Prod.fst

/-- Future heads exclude the current head. Each link retains its actual
admissible full source, width equality and complete original map. -/
def PhysicalTrace : Nat → (Nat → Nat) → List (List Nat) → (Nat → Nat) → Prop
  | _, q, [], z => q = z
  | n, q, w :: rest, z =>
      8 ≤ n ∧ Admissible n q ∧
      ∃ (m : Nat) (r : Nat → Nat),
        nextWidth q n = m ∧
        (∀ i, i < m → nextColumns q n i = r i) ∧
        wordPrefix r 7 = w ∧ PhysicalTrace m r rest z

theorem physical_trace_survives
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z)
    (allowed : List Nat) (permitted : z 7 ∈ allowed) :
    q 7 ∈ propagate (wordPrefix q 7 :: words) allowed := by
  induction words generalizing n q with
  | nil =>
    change q = z at trace
    subst q
    simpa only [propagate] using permitted
  | cons w rest ih =>
    rcases trace with ⟨room, ad, m, r, width, maps, head, tail⟩
    have next := ih m r tail
    have lifted := actual_eighth_lift n m q r
      (propagate (wordPrefix r 7 :: rest) allowed)
      room ad width maps next
    change q 7 ∈
      (liftCandidates (wordPrefix q 7) w
        (propagate (w :: rest) allowed)).map Prod.fst
    rw [← head]
    exact List.mem_map.mpr ⟨(q 7, carry q (n-7)), lifted, rfl⟩

theorem physical_trace_empty_impossible
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z)
    (allowed : List Nat) (permitted : z 7 ∈ allowed)
    (empty : propagate (wordPrefix q 7 :: words) allowed = []) : False := by
  have survives := physical_trace_survives n q words z trace allowed permitted
  rw [empty] at survives
  exact List.not_mem_nil survives

theorem physical_trace_unrestricted_empty_impossible
    (n : Nat) (q : Nat → Nat) (words : List (List Nat)) (z : Nat → Nat)
    (trace : PhysicalTrace n q words z) (lastBound : z 7 ≤ 18)
    (empty : propagate (wordPrefix q 7 :: words) (List.range 19) = []) :
    False := by
  exact physical_trace_empty_impossible n q words z trace (List.range 19)
    (List.mem_range.mpr (by omega)) empty

theorem three_step_empty_impossible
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
      (List.range 19) = []) : False := by
  have trace : PhysicalTrace n0 q0
      [wordPrefix q1 7, wordPrefix q2 7, wordPrefix q3 7] q3 := by
    refine ⟨room0, ad0, n1, q1, width0, maps0, rfl, ?_⟩
    refine ⟨room1, ad1, n2, q2, width1, maps1, rfl, ?_⟩
    refine ⟨room2, ad2, n3, q3, width2, maps2, rfl, ?_⟩
    rfl
  exact physical_trace_unrestricted_empty_impossible n0 q0
    [wordPrefix q1 7, wordPrefix q2 7, wordPrefix q3 7] q3
    trace lastBound empty

#print axioms propagate
#print axioms PhysicalTrace
#print axioms physical_trace_survives
#print axioms physical_trace_empty_impossible
#print axioms physical_trace_unrestricted_empty_impossible
#print axioms three_step_empty_impossible
end Direct196Overflow.EighthBoundaryTrace

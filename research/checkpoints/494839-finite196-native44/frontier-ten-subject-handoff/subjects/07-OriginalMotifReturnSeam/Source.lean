import P196.OriginalMotifCarryCoefficient

/-!
Finite returned-calendar seam for complete original MotifEdges.
The qualified actual-carry theorem already determines overflow from the
source Frame, so this adapter does not require the pending DecimalWidth
module or construct another periodic extension.

The endpoint edge is the supplied first edge transported through the
literal full Frame return. The final result identifies a supplied NEXT
edge's overflow with the cyclic next index, including the last phase.
All caps, ports, terminal data and layout proofs remain in MotifEdge.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifReturnSeam
open P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

/-- The source Frame fixes the actual overflow, independently of the
target Frame or the choice of a complete edge witness. -/
theorem motif_edge_overflow_source_eq
    {a a' b b' : Frame} (e : MotifEdge a b) (e' : MotifEdge a' b')
    (hsource : a = a') :
    e.overflow = e'.overflow := by
  cases hsource
  exact (P196.OriginalMotifCarryCoefficient.motif_edge_carry e 0).symm.trans
    (P196.OriginalMotifCarryCoefficient.motif_edge_carry e' 0)

/- Literal private equality-transport adapter from Root's
OriginalMotifReturnedScalarCapPhase source6157. No private import or
native qualification is inferred from the copy. -/
private theorem edge_source_transport {a a' b : Frame}
    (e : MotifEdge a b) (ha : a = a') :
    ∃ e' : MotifEdge a' b, e'.overflow = e.overflow := by
  cases ha
  exact ⟨e, rfl⟩

/-- A finite full return supplies a complete outgoing edge at its
endpoint, with exactly the first edge's overflow. -/
theorem returned_endpoint_edge
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) :
    ∃ endpoint : MotifEdge (f p) (f 1),
      endpoint.overflow = (e 0 hp).overflow := by
  exact edge_source_transport (e 0 hp) hreturn.symm

/-- Any complete edge leaving the next phase has the cyclic next
overflow. This is the next edge's bit, including the wrap from p to 0. -/
theorem returned_next_edge_overflow
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (j : Nat) (hj : j < p) {b : Frame}
    (nextEdge : MotifEdge (f (j+1)) b) :
    nextEdge.overflow =
      (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow := by
  have hframe : f (j+1) = f ((j+1) % p) := by
    by_cases hnext : j+1 < p
    · simp only [Nat.mod_eq_of_lt hnext]
    · have hlast : j+1 = p := by omega
      simpa only [hlast, Nat.mod_self] using hreturn
  exact motif_edge_overflow_source_eq nextEdge
    (e ((j+1) % p) (Nat.mod_lt (j+1) hp)) hframe

end P196.OriginalMotifReturnSeam

#print axioms P196.OriginalMotifReturnSeam.motif_edge_overflow_source_eq
#print axioms P196.OriginalMotifReturnSeam.returned_endpoint_edge
#print axioms P196.OriginalMotifReturnSeam.returned_next_edge_overflow

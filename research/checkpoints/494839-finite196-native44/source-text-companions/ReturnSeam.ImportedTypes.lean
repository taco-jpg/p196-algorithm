import P196.OriginalMotifReturnSeam
open P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ {a a' b b' : Frame} (e : MotifEdge a b) (e' : MotifEdge a' b')
    (hsource : a = a'),
    e.overflow = e'.overflow :=
  P196.OriginalMotifReturnSeam.motif_edge_overflow_source_eq

example :
  ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0),
    ∃ endpoint : MotifEdge (f p) (f 1),
      endpoint.overflow = (e 0 hp).overflow :=
  P196.OriginalMotifReturnSeam.returned_endpoint_edge

example :
  ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (j : Nat) (hj : j < p) {b : Frame}
    (nextEdge : MotifEdge (f (j+1)) b),
    nextEdge.overflow =
      (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow :=
  P196.OriginalMotifReturnSeam.returned_next_edge_overflow

#print axioms P196.OriginalMotifReturnSeam.motif_edge_overflow_source_eq
#print axioms P196.OriginalMotifReturnSeam.returned_endpoint_edge
#print axioms P196.OriginalMotifReturnSeam.returned_next_edge_overflow

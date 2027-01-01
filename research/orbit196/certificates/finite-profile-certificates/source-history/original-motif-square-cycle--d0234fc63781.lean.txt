import P196.OriginalMotifSquareCycle

open P196.OriginalMotifCertificate
open P196.OriginalMotifSquare
open P196.OriginalMotifBaseSafety
open P196.OriginalMotifSquareCycle
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)

set_option autoImplicit false
set_option Elab.async false

-- Complete imported definition equation and all public theorem types.
example : ∀ (A : List Nat),
    P196.OriginalMotifSquareCycle.canonicalHalf A = A.take (A.length / 2) := by
  intro A
  rfl

example : ∀ (A B : List Nat) (h : A = B ++ B),
  canonicalHalf A = B :=
  P196.OriginalMotifSquareCycle.canonicalHalf_square

example : ∀ (t : Nat) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (j : Nat) (hj : j ≤ t),
  (f j).motif =
          canonicalHalf (f j).motif ++ canonicalHalf (f j).motif ∧
        canonicalHalf (f j).motif ≠ [] :=
  P196.OriginalMotifSquareCycle.returning_cycle_canonical_square

example : ∀ (t : Nat) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (j : Nat) (hj : j < t),
  ∃ d : MotifEdge
          (halfFrame (f j) (canonicalHalf (f j).motif))
          (halfFrame (f (j+1)) (canonicalHalf (f (j+1)).motif)),
        d.added = 2 * (e j hj).added ∧
        d.port = (e j hj).port ∧ d.finish = (e j hj).finish :=
  P196.OriginalMotifSquareCycle.returning_cycle_canonical_half_edge

example : ∀ (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (hsafe : ∀ j, j < t → noBadDFA.accepts ((f j).word 0)),
  ∃ C : BaseSafeMotifCertificate t,
        (∀ j : Fin t, C.frame j =
          halfFrame (f j.val) (canonicalHalf (f j.val).motif)) ∧
        (∀ j : Fin t, (C.next j).val =
          if j.val + 1 < t then j.val + 1 else 0) ∧
        (∀ j : Fin t,
          (C.edge j).added = 2 * (e j.val j.isLt).added ∧
          (C.edge j).port = (e j.val j.isLt).port ∧
          (C.edge j).finish = (e j.val j.isLt).finish) ∧
        (∀ (j : Fin t) (k : Nat),
          (C.frame j).word (2*k+1) = (f j.val).word k) ∧
        (∀ j : Fin t,
          0 < (C.frame j).motif.length ∧
          2 * (C.frame j).motif.length = (f j.val).motif.length ∧
          (C.frame j).motif.length < (f j.val).motif.length) :=
  P196.OriginalMotifSquareCycle.returning_cycle_half_certificate

#print axioms P196.OriginalMotifSquareCycle.canonicalHalf_square
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_canonical_square
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_canonical_half_edge
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_half_certificate

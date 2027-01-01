import P196.OriginalMotifCycleBudget
import P196.OriginalMotifSquareSafety

/-!
Canonical square reduction of a finite returned original motif path.
Only the initial motif is supplied as a nonempty square. The existing
rigid-cycle theorem removes bridges; the external square-loop theorem
propagates the square and supplies each exact half edge. Canonical halves
make repeated frames, including the final wrap, agree literally.
The original complete caps and true center are unchanged. Safety is
transported only by OriginalMotifSquareSafety, without a monitor proof.
SOURCE_ONLY_UNCOMPILED. No certificate occurrence is asserted.
-/
namespace P196.OriginalMotifSquareCycle

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifSquare
open P196.OriginalMotifSquareSafety
open P196.OriginalMotifBaseSafety
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A literal, uniquely determined half, independent of any chosen path. -/
def canonicalHalf (A : List Nat) : List Nat :=
  A.take (A.length / 2)

theorem canonicalHalf_square (A B : List Nat) (h : A = B ++ B) :
    canonicalHalf A = B := by
  subst A
  unfold canonicalHalf
  have hlen : (B ++ B).length / 2 = B.length := by
    simp only [List.length_append]
    omega
  rw [hlen]
  exact List.take_left

private theorem nonempty_length_pos {A : List Nat} (h : A ≠ []) :
    0 < A.length := by
  have hz : A.length ≠ 0 := by
    intro he
    exact h (List.length_eq_zero_iff.mp he)
  omega

/-- Every reached frame has the canonical nonempty square. No compatible
half is assumed at any later frame or at the return endpoint. -/
theorem returning_cycle_canonical_square
    (t : Nat) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (j : Nat) (hj : j ≤ t) :
    (f j).motif =
        canonicalHalf (f j).motif ++ canonicalHalf (f j).motif ∧
      canonicalHalf (f j).motif ≠ [] := by
  revert hj
  induction j with
  | zero =>
    intro hj
    have hh := canonicalHalf_square (f 0).motif B hB
    rw [hh]
    exact ⟨hB, hne⟩
  | succ j ih =>
    intro hj
    have hlt : j < t := by omega
    have hs := ih (by omega)
    have hr := returning_cycle_rigid_left t f e hreturn j hlt
    obtain ⟨X, hX, hloop⟩ :=
      motif_edge_square_output (e j hlt)
        (canonicalHalf (f j).motif) hs.2 hs.1 hr.2.1
    have hlen := edge_motif_length (e j hlt)
    have hsource := congrArg List.length hs.1
    have htarget := congrArg List.length hX
    simp only [List.length_append] at hsource htarget
    have hpositive := nonempty_length_pos hs.2
    have hXne : X ≠ [] := by
      intro hx
      have hz : X.length = 0 := congrArg List.length hx
      omega
    have hh := canonicalHalf_square (f (j+1)).motif X hX
    change (f (j+1)).motif =
        canonicalHalf (f (j+1)).motif ++
          canonicalHalf (f (j+1)).motif ∧
      canonicalHalf (f (j+1)).motif ≠ []
    rw [hh]
    exact ⟨hX, hXne⟩

/-- The exact original caps, center, input/output ports and finish are
retained while the exponent gain doubles. The target half is canonical,
rather than a separately supplied existential choice. -/
theorem returning_cycle_canonical_half_edge
    (t : Nat) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (j : Nat) (hj : j < t) :
    ∃ d : MotifEdge
        (halfFrame (f j) (canonicalHalf (f j).motif))
        (halfFrame (f (j+1)) (canonicalHalf (f (j+1)).motif)),
      d.added = 2 * (e j hj).added ∧
      d.port = (e j hj).port ∧ d.finish = (e j hj).finish := by
  have hs := returning_cycle_canonical_square t f e hreturn B hne hB
    j (by omega)
  have ht := returning_cycle_canonical_square t f e hreturn B hne hB
    (j+1) (by omega)
  have hr := returning_cycle_rigid_left t f e hreturn j hj
  have htarget : (f (j+1)).motif ≠ [] := by
    intro hz
    have hlen := congrArg List.length ht.1
    have hzlen : (f (j+1)).motif.length = 0 := congrArg List.length hz
    simp only [List.length_append] at hlen
    have hp := nonempty_length_pos ht.2
    omega
  obtain ⟨X, hX, d, hadd, hport, hfinish⟩ :=
    square_edge_halves (e j hj) (canonicalHalf (f j).motif)
      hs.2 hs.1 hr.2.1 (hr.2.2.1 htarget)
  have hh := canonicalHalf_square (f (j+1)).motif X hX
  subst X
  exact ⟨d, hadd, hport, hfinish⟩

private def castEdgeTarget {a b c : Frame} (h : b = c)
    (d : MotifEdge a b) : MotifEdge a c :=
  h ▸ d

private theorem castEdgeTarget_added {a b c : Frame} (h : b = c)
    (d : MotifEdge a b) :
    (castEdgeTarget h d).added = d.added := by
  cases h
  rfl

private theorem castEdgeTarget_port {a b c : Frame} (h : b = c)
    (d : MotifEdge a b) :
    (castEdgeTarget h d).port = d.port := by
  cases h
  rfl

private theorem castEdgeTarget_finish {a b c : Frame} (h : b = c)
    (d : MotifEdge a b) :
    (castEdgeTarget h d).finish = d.finish := by
  cases h
  rfl

/-- A single initial square determines a globally consistent reduced
certificate on the finite returned path. Safety is required only for the
ORIGINAL finite base words. Full-word equality preserves every original
entry word, not merely its width, mass, prefix or center. -/
theorem returning_cycle_half_certificate
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j+1)))
    (hreturn : f t = f 0)
    (B : List Nat) (hne : B ≠ [])
    (hB : (f 0).motif = B ++ B)
    (hsafe : ∀ j, j < t → noBadDFA.accepts ((f j).word 0)) :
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
        (C.frame j).motif.length < (f j.val).motif.length) := by
  classical
  let g : Nat → Frame := fun j =>
    halfFrame (f j) (canonicalHalf (f j).motif)
  let next : Fin t → Fin t := fun j =>
    if h : j.val + 1 < t then ⟨j.val + 1, h⟩ else ⟨0, ht⟩
  have hgreturn : g t = g 0 :=
    congrArg (fun a : Frame => halfFrame a (canonicalHalf a.motif)) hreturn
  have hnext : ∀ j : Fin t, g (j.val+1) = g (next j).val := by
    intro j
    by_cases h : j.val + 1 < t
    · simp only [next, dif_pos h]
    · have hlast : j.val + 1 = t := by omega
      simp only [next, dif_neg h]
      rw [hlast]
      exact hgreturn
  have he : ∀ j : Fin t,
      ∃ d : MotifEdge (g j.val) (g (j.val+1)),
        d.added = 2 * (e j.val j.isLt).added ∧
        d.port = (e j.val j.isLt).port ∧
        d.finish = (e j.val j.isLt).finish := by
    intro j
    exact returning_cycle_canonical_half_edge
      t f e hreturn B hne hB j.val j.isLt
  let rawEdge : ∀ j : Fin t, MotifEdge (g j.val) (g (j.val+1)) :=
    fun j => Classical.choose (he j)
  have hraw : ∀ j : Fin t,
      (rawEdge j).added = 2 * (e j.val j.isLt).added ∧
      (rawEdge j).port = (e j.val j.isLt).port ∧
      (rawEdge j).finish = (e j.val j.isLt).finish :=
    fun j => Classical.choose_spec (he j)
  let closedEdge : ∀ j : Fin t, MotifEdge (g j.val) (g (next j).val) :=
    fun j => castEdgeTarget (hnext j) (rawEdge j)
  have hclosed : ∀ j : Fin t,
      (closedEdge j).added = 2 * (e j.val j.isLt).added ∧
      (closedEdge j).port = (e j.val j.isLt).port ∧
      (closedEdge j).finish = (e j.val j.isLt).finish := by
    intro j
    change (castEdgeTarget (hnext j) (rawEdge j)).added =
        2 * (e j.val j.isLt).added ∧
      (castEdgeTarget (hnext j) (rawEdge j)).port = (e j.val j.isLt).port ∧
      (castEdgeTarget (hnext j) (rawEdge j)).finish = (e j.val j.isLt).finish
    rw [castEdgeTarget_added, castEdgeTarget_port, castEdgeTarget_finish]
    exact hraw j
  let C : BaseSafeMotifCertificate t :=
    { frame := fun j => g j.val
      next := next
      edge := closedEdge
      safe_base := by
        intro j
        have hs := returning_cycle_canonical_square
          t f e hreturn B hne hB j.val (by omega)
        exact (half_frame_accepts_iff (f j.val)
          (canonicalHalf (f j.val).motif) hs.1 0).mpr
            (hsafe j.val j.isLt) }
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rfl
  · intro j
    change (next j).val =
      if j.val + 1 < t then j.val + 1 else 0
    by_cases h : j.val + 1 < t
    · simp only [next, dif_pos h, if_pos h]
    · simp only [next, dif_neg h, if_neg h]
  · intro j
    exact hclosed j
  · intro j k
    have hs := returning_cycle_canonical_square
      t f e hreturn B hne hB j.val (by omega)
    exact square_word_reparam (f j.val)
      (canonicalHalf (f j.val).motif) k hs.1
  · intro j
    have hs := returning_cycle_canonical_square
      t f e hreturn B hne hB j.val (by omega)
    have hp := nonempty_length_pos hs.2
    have hlen := congrArg List.length hs.1
    simp only [List.length_append] at hlen
    change 0 < (canonicalHalf (f j.val).motif).length ∧
      2 * (canonicalHalf (f j.val).motif).length =
        (f j.val).motif.length ∧
      (canonicalHalf (f j.val).motif).length < (f j.val).motif.length
    omega

#print axioms P196.OriginalMotifSquareCycle.canonicalHalf_square
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_canonical_square
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_canonical_half_edge
#print axioms P196.OriginalMotifSquareCycle.returning_cycle_half_certificate

end P196.OriginalMotifSquareCycle

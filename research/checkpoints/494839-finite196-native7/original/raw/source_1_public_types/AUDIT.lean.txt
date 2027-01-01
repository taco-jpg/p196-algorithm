import P196.OriginalMotifPrefixCycle

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle

set_option autoImplicit false
set_option Elab.async false

example : Nat → Type :=
  P196.OriginalMotifPrefixCycle.MotifDynamics

example : ∀ {p : Nat} (frame : Fin p → Frame) (next : Fin p → Fin p)
    (edge : ∀ i, MotifEdge (frame i) (frame (next i))),
    MotifDynamics p :=
  @P196.OriginalMotifPrefixCycle.MotifDynamics.mk

example : ∀ {p : Nat} (C : MotifDynamics p), Fin p → Frame :=
  @P196.OriginalMotifPrefixCycle.MotifDynamics.frame

example : ∀ {p : Nat} (C : MotifDynamics p), Fin p → Fin p :=
  @P196.OriginalMotifPrefixCycle.MotifDynamics.next

example : ∀ {p : Nat} (C : MotifDynamics p),
    ∀ i, MotifEdge (C.frame i) (C.frame (C.next i)) :=
  @P196.OriginalMotifPrefixCycle.MotifDynamics.edge

example : ∀ {p : Nat} (C : MotifCertificate p),
    MotifDynamics p :=
  @P196.OriginalMotifPrefixCycle.certificateDynamics

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat),
    Nat → Fin p × Nat :=
  @P196.OriginalMotifPrefixCycle.certificateState

example : ∀ (f : Frame) (k added m : Nat)
    (hroom : m ≤ (f.left ++ motifPower f.motif (k + 1)).length),
    ∀ j, j < m →
      (f.word (k + added)).pairs.getD j 0 =
        (f.word k).pairs.getD j 0 :=
  @P196.OriginalMotifPrefixCycle.frame_prefix_stable

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k),
    ∀ t,
      foldPrefix (iterPairs q L t).1 (iterPairs q L t).2 =
        (C.frame (certificateState C i k t).1).word
          (certificateState C i k t).2 :=
  @P196.OriginalMotifPrefixCycle.certificate_iterPairs_frame

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L t m : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hreturn : C.frame (certificateState C i k t).1 = C.frame i)
    (hroom : m ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length),
    ∀ j, j < m → (iterPairs q L t).2 j = q j :=
  @P196.OriginalMotifPrefixCycle.certificate_return_initial_columns

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length),
    C.frame (certificateState C i k 6).1 ≠ C.frame i :=
  @P196.OriginalMotifPrefixCycle.supplied_motif_no_six_return

example : ∀ {p : Nat}
    (C : MotifDynamics p) (i : Fin p)
    (hmotif : (C.frame i).motif ≠ []),
    C.frame (certificateState C i 2 6).1 ≠ C.frame i :=
  @P196.OriginalMotifPrefixCycle.motif_certificate_no_six_frame_return

#print axioms P196.OriginalMotifPrefixCycle.frame_prefix_stable
#print axioms P196.OriginalMotifPrefixCycle.certificate_iterPairs_frame
#print axioms P196.OriginalMotifPrefixCycle.certificate_return_initial_columns
#print axioms P196.OriginalMotifPrefixCycle.supplied_motif_no_six_return
#print axioms P196.OriginalMotifPrefixCycle.motif_certificate_no_six_frame_return

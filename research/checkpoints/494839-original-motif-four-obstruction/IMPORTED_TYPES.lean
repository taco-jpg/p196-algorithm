import P196.OriginalMotifFourObstruction

/-! Complete imported public types. Source-only until an original native run. -/
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.Agent4.Saturation P196.Agent4.WholeWord

example : ∀ (q : Nat → Nat) (L n : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L n).2 = prefix3 q),
    2 * (iterPairs q L n).1 ≤ 2 * L + n ∧
      n + 10 * L ≤ 10 * (iterPairs q L n).1 :=
  @P196.OriginalMotifFourObstruction.actual_closed_prefix_width_bounds

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length),
    C.frame (certificateState C i k 4).1 ≠ C.frame i :=
  @P196.OriginalMotifFourObstruction.supplied_motif_no_four_return

example : ∀ {p : Nat} (C : MotifDynamics p) (i : Fin p)
    (hmotif : (C.frame i).motif ≠ []),
    C.frame (certificateState C i 2 4).1 ≠ C.frame i :=
  @P196.OriginalMotifFourObstruction.motif_dynamics_no_four_frame_return

example : ∀ {p : Nat} (C : MotifDynamics p) (i : Fin p),
    C.frame (certificateState C i 2 4).1 ≠ C.frame i :=
  @P196.OriginalMotifFourObstruction.motif_dynamics_no_four_return

#print axioms P196.OriginalMotifFourObstruction.actual_closed_prefix_width_bounds
#print axioms P196.OriginalMotifFourObstruction.supplied_motif_no_four_return
#print axioms P196.OriginalMotifFourObstruction.motif_dynamics_no_four_frame_return
#print axioms P196.OriginalMotifFourObstruction.motif_dynamics_no_four_return

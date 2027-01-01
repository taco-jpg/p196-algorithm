import P196.OriginalMotifScalarFromProfile
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifScalarFromProfile
open PaperThreeRun
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false

#check (frame_long_block_scalar :
  ∀ (f : Frame) (k : Nat) (xs ys : List Nat) (a n : Nat),
    f.motif ≠ [] →
    (f.word k).pairs = xs ++ (List.replicate n a ++ ys) →
    f.left.length + f.right.length + f.motif.length ≤ n →
    f.motif = motifPower [a] f.motif.length)
#check (actual_cofinal_homogeneous_block :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (c : Candidate), ActualProfile q L threshold c →
    ∀ T H : Nat, ∃ t n a : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n a ++ ys))
#check (actual_profile_forces_scalar_phase :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (c : Candidate), ActualProfile q L threshold c →
    ∀ (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat),
    (C.frame v).motif ≠ [] →
    foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k →
    ∃ t a : Nat,
      (C.frame (certificateState C v k t).1).motif =
        motifPower [a] (C.frame v).motif.length)
#check (primitive_attachment_of_actual_profile_is_scalar :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (c : Candidate), ActualProfile q L threshold c →
    ∀ (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat),
    (C.frame v).motif ≠ [] →
    foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k →
    (∀ i : Fin p, ∀ (B : List Nat) (r : Nat),
      B ≠ [] → 1 < r → (C.frame i).motif ≠ motifPower B r) →
    (C.frame v).motif.length = 1)
#print axioms P196.OriginalMotifScalarFromProfile.frame_long_block_scalar
#print axioms P196.OriginalMotifScalarFromProfile.actual_cofinal_homogeneous_block
#print axioms P196.OriginalMotifScalarFromProfile.actual_profile_forces_scalar_phase
#print axioms P196.OriginalMotifScalarFromProfile.primitive_attachment_of_actual_profile_is_scalar

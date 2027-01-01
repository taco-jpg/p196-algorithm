import P196.OriginalMotifSpatialPeriod
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifSpatialPeriod
set_option autoImplicit false
#check (power_stride :
  ∀ (B : List Nat) (n j : Nat),
    j+B.length < (motifPower B n).length →
    (motifPower B n).getD (j+B.length) 0 = (motifPower B n).getD j 0)
#check (frame_stride :
  ∀ (f : Frame) (k j : Nat), f.left.length ≤ j →
    j+f.motif.length < (f.left ++ motifPower f.motif (k+1)).length →
    (f.word k).pairs.getD (j+f.motif.length) 0 = (f.word k).pairs.getD j 0)
#check (actual_uniform_spatial_period :
  ∀ {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat)
    (q : Nat → Nat) (L A B : Nat), Admissible L q →
    foldPrefix L q = (C.frame i).word k →
    (∀ v : Fin p, (C.frame v).left.length ≤ A ∧ (C.frame v).right.length ≤ B) →
    ∀ t j, A ≤ j → j+(C.frame i).motif.length+B < (iterPairs q L t).1/2 →
    (iterPairs q L t).2 (j+(C.frame i).motif.length) = (iterPairs q L t).2 j)
#check (actual_eventual_spatial_period :
  ∀ {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat)
    (q : Nat → Nat) (L : Nat), Admissible L q →
    foldPrefix L q = (C.frame i).word k → (C.frame i).motif ≠ [] →
    ∃ m A B : Nat, 0 < m ∧ ∀ t j, A ≤ j →
      j+m+B < (iterPairs q L t).1/2 →
      (iterPairs q L t).2 (j+m) = (iterPairs q L t).2 j)
#check (no_motif_of_interior_disagreements :
  ∀ (q : Nat → Nat) (L : Nat), Admissible L q →
    (∀ m A B : Nat, 0 < m → ∃ t j, A ≤ j ∧
      j+m+B < (iterPairs q L t).1/2 ∧
      (iterPairs q L t).2 (j+m) ≠ (iterPairs q L t).2 j) →
    ∀ {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat),
      (C.frame i).motif ≠ [] → foldPrefix L q ≠ (C.frame i).word k)
#print axioms P196.OriginalMotifSpatialPeriod.power_stride
#print axioms P196.OriginalMotifSpatialPeriod.frame_stride
#print axioms P196.OriginalMotifSpatialPeriod.actual_uniform_spatial_period
#print axioms P196.OriginalMotifSpatialPeriod.actual_eventual_spatial_period
#print axioms P196.OriginalMotifSpatialPeriod.no_motif_of_interior_disagreements

#check (interval_period_constant :
  ∀ (q : Nat → Nat) (a b m x c : Nat), 0 < m → a ≤ x → x+m ≤ b →
    (∀ j, a ≤ j → j+m < b → q (j+m) = q j) →
    (∀ j, x ≤ j → j < x+m → q j = c) →
    ∀ y, a ≤ y → y < b → q y = c)
#check (deep_block_outlier_forces_stride_disagreement :
  ∀ (q : Nat → Nat) (N m A B x y c : Nat),
    0 < m → A ≤ x → x+m+B ≤ N → A ≤ y → y+B < N →
    (∀ z, x ≤ z → z < x+m → q z = c) → q y ≠ c →
    ∃ j, A ≤ j ∧ j+m+B < N ∧ q (j+m) ≠ q j)
#check (iterPairs_restart :
  ∀ (q : Nat → Nat) (L u t : Nat),
    iterPairs (iterPairs q L u).2 (iterPairs q L u).1 t = iterPairs q L (u+t))
#check (no_late_motif_of_cofinal_blocks :
  ∀ (q : Nat → Nat) (L : Nat), Admissible L q →
    (∀ T m A B : Nat, 0 < m →
      ∃ t x y c : Nat, T ≤ t ∧ A ≤ x ∧
        x+m+B ≤ (iterPairs q L t).1/2 ∧
        A ≤ y ∧ y+B < (iterPairs q L t).1/2 ∧
        (∀ z, x ≤ z → z < x+m → (iterPairs q L t).2 z = c) ∧
        (iterPairs q L t).2 y ≠ c) →
    ∀ (u : Nat) {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat),
      (C.frame i).motif ≠ [] →
      foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 ≠ (C.frame i).word k)
#print axioms P196.OriginalMotifSpatialPeriod.interval_period_constant
#print axioms P196.OriginalMotifSpatialPeriod.deep_block_outlier_forces_stride_disagreement
#print axioms P196.OriginalMotifSpatialPeriod.iterPairs_restart
#print axioms P196.OriginalMotifSpatialPeriod.no_late_motif_of_cofinal_blocks

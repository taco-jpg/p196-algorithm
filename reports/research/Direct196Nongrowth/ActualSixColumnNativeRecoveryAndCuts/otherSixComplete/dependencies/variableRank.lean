import P196.Sprint.Agent02.Long196

/-!
Source-only adapters for existing variable-width rank descent.
The checked predecessor relation is restricted only by the existing long-row
length guard. The actual 196 adapter reuses the established time-50 canonical
representation and rank_long; it performs no orbit evaluation or rank induction.
-/
namespace Direct196Nongrowth.Actual196VariableWidthRank

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.Certificate
open Agent124.PrefixK Agent124.PrefixR Agent124.Forward Sprint.Agent02

/-- Checked complete prefix rows give the existing long-row closure at any width. -/
theorem checked_prefix_rows_closed
    (tree : RankTree) (k : Nat)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors) :
    RowsClosed k (lookup tree) := by
  intro w r _ hRank q hPred
  have hPrefix : q ∈ SevenColumn.prefixPredecessors w := by
    unfold longPred at hPred
    split at hPred
    · exact hPred
    · contradiction
  exact @checkedRows_closed tree SevenColumn.prefixPredecessors hRows
    w q r hRank hPrefix

/-- A checked rank of the SAME canonical 196 prefix bounds elapsed time after 50.
The width is any positive k at most 24; no short-row certificate is required. -/
theorem numeric196_time_le_rank
    (tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors)
    (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (r : Nat)
    (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r) :
    t - 50 ≤ r := by
  have hTime : 50 + (t - 50) = t := by omega
  have hOrbit : orbit 196 t = orbit N50 (t - 50) := by
    calc
      orbit 196 t = orbit 196 (50 + (t - 50)) :=
        congrArg (orbit 196) hTime.symm
      _ = orbit (orbit 196 50) (t - 50) :=
        LychrelCertificates.orbit_add 196 50 (t - 50)
      _ = orbit N50 (t - 50) := by rw [orbit196_50]
  obtain ⟨e, he, hRep⟩ :=
    iterPairs_representation N50 d50 q50 24 (t - 50)
      canonical50 (fun _ _ => rfl)
  have hd' : Canonical (orbit N50 (t - 50)) d L := by
    rw [← hOrbit]
    exact hd
  obtain ⟨hWidth, hDigits⟩ :=
    @SevenColumnKernel.PalindromeBridge.canonical_unique
      (orbit N50 (t - 50)) d e L (iterPairs q50 24 (t - 50)).1 hd' he
  subst L
  have hRepD : ∀ i, i < (iterPairs q50 24 (t - 50)).1 →
      columnSum d (iterPairs q50 24 (t - 50)).1 i =
        (iterPairs q50 24 (t - 50)).2 i := by
    intro i hi
    calc
      columnSum d (iterPairs q50 24 (t - 50)).1 i =
          columnSum e (iterPairs q50 24 (t - 50)).1 i := by
        unfold columnSum reflected
        rw [hDigits i hi,
          hDigits ((iterPairs q50 24 (t - 50)).1 - 1 - i) (by omega)]
      _ = (iterPairs q50 24 (t - 50)).2 i := hRep i hi
  have hLong : k ≤ (iterPairs q50 24 (t - 50)).1 :=
    Nat.le_trans hk24 (iterPairs_width_ge q50 24 (t - 50))
  have hProjection :=
    projectK_congr k (columnSum d (iterPairs q50 24 (t - 50)).1)
      (iterPairs q50 24 (t - 50)).2
      (iterPairs q50 24 (t - 50)).1 hRepD
  rw [projectK_long k (columnSum d (iterPairs q50 24 (t - 50)).1)
      (iterPairs q50 24 (t - 50)).1 hLong,
    projectK_long k (iterPairs q50 24 (t - 50)).2
      (iterPairs q50 24 (t - 50)).1 hLong] at hProjection
  have hRankIter :
      lookup tree (wordPrefix (iterPairs q50 24 (t - 50)).2 k) = some r := by
    rw [← hProjection]
    exact hRank
  have hAdmissible : Admissible 24 q50 :=
    canonical_admissible N50 d50 24 canonical50
  exact @Sprint.Agent02.rank_long k (by omega) (lookup tree)
    (checked_prefix_rows_closed tree k hRows) q50 24 hAdmissible hk24
    (t - 50) r hRankIter

end Direct196Nongrowth.Actual196VariableWidthRank

import LiteralDenseQualifierHead

namespace Fusion196.LiteralCapFourHeadPairObstruction
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Fusion196.PrefixHorizon
open Fusion196.CanonicalRLEUnique Fusion196.LiteralChainInterval Fusion196.LiteralCanonicalCountConcat Fusion196.LiteralMaximalCofinalRuns Fusion196.LiteralQualifiedPairCount Fusion196.LiteralHeadExceptionDensity Fusion196.LiteralCenterEpisodeBudget Fusion196.LiteralSuffixCenterHorizon Fusion196.LiteralPartialQualifiedCap Fusion196.LiteralPartialQualifiedPositions Fusion196.LiteralProtectedRunIndex Fusion196.LiteralReversalSignature Fusion196.LiteralOpposedAlternations Fusion196.LiteralMirrorStock Native610.OppositeVirtual Native610.StableStockResize Native610.SeedHeader
open Native610.SixTemporalInterior (A)
open Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LiteralDenseQualifierHead Fusion196.LiteralPhysicalCellSlot
open Fusion196.LiteralQualifiedInterfaceIncrement
set_option autoImplicit false
set_option Elab.async false

/-- Two successive actual full cap4 rows with nonstable GLOBAL heads
cannot start with two qualifying maximal stable runs. The original
target witnesses and slot increments are reused on the SAME successor.
No clock, return, outside-stock bound, or qualifier persistence is assumed. -/
theorem two_cap_four_nonstable_heads_exclude_two_qualified_runs
    (row : Row) (t B : Nat) (hB : 3≤B)
    (hcap0 : adjacentCount (fullCoefficients (rowOrbit row t).word)≤4)
    (hcap1 : adjacentCount (fullCoefficients (rowOrbit row (t+1)).word)≤4)
    (hhead0 : ¬A ((rowOrbit row t).col 0))
    (hhead1 : ¬A ((rowOrbit row (t+1)).col 0)) :
    (rowSignature row t B).length<2 := by
  by_cases hq : 2≤(rowSignature row t B).length
  · apply False.elim
    let rs:=chosenRLE (rowOrbit row t).word.pairs
    have hspec:=chosen_rle_spec (rowOrbit row t).word.pairs
    have hn:=canonical_count_bound _ rs
      (adjacentCount (rowOrbit row t).word.pairs) hspec.1 hspec.2 (by omega)
    rw [full_adjacent_exact] at hcap0 hcap1
    have hq' : 2≤longStableCount rs B := by
      simpa [rowSignature,longLabels,longStableCount,rs] using hq
    have hqle : longStableCount rs B≤rs.length := List.length_filter_le _ _
    have hpos : 0<rs.length := by omega
    have hfirstBound:=qual_at_bound B rs 0
    have hfirst : qualAt B rs 0=0 := by
      by_cases hz : qualAt B rs 0=0
      · exact hz
      · have hf : qualAt B rs 0=1 := by omega
        have hqual:=(qual_at_one_iff B rs 0 hpos).mp hf
        have hwidth:=hspec.1.2 rs[0] (List.getElem_mem hpos)
        have hcell:=(canonical_source_cell row t 0 0 hpos hwidth).2
        change (rowOrbit row t).col (runOffset rs 0+0)=rs[0].1 at hcell
        have hz : runOffset rs 0=0 := by simp [runOffset,renderRuns]
        rw [hz,Nat.zero_add] at hcell
        apply False.elim
        apply hhead0
        rw [hcell]
        exact hqual.1
    have hp:=partial_qualified_target_adjacency row t B hB
    change (3-rowOver row t)*qualifiedPairCount B rs≤
      adjacentCount (rowOrbit row (t+1)).word.pairs at hp
    have hpBound : qualifiedPairCount B rs≤1 := by
      rcases row_over_bit row t with hg|hg
      · rw [hg] at hp
        omega
      · rw [hg] at hp
        omega
    have hend:=qual_at_bound B rs (rs.length-1)
    have hep:=qualified_pair_endpoint_bound B rs hpos
    have hlen : rs.length=3 := by omega
    have hsum:=qual_at_sum B rs
    rw [hlen] at hsum
    simp only [timeSum] at hsum
    have hb1:=qual_at_bound B rs 1
    have hb2:=qual_at_bound B rs 2
    have hf1 : qualAt B rs 1=1 := by omega
    have hf2 : qualAt B rs 2=1 := by omega
    have hq1:=(qual_at_one_iff B rs 1 (by omega)).mp hf1
    have hq2:=(qual_at_one_iff B rs 2 (by omega)).mp hf2
    have hs1:=qualified_target_cell row t B 1 hB (by change 1<rs.length;omega) hq1
    change runOffset rs 1+1<(rowOrbit row (t+1)).size/2 ∧
      A ((rowOrbit row (t+1)).col (runOffset rs 1+1)) at hs1
    have he1 : sourceWitness row t B 1=runOffset rs 1+1 := by
      unfold sourceWitness
      change runOffset rs 1+(if qualifies B (rs[1]?.getD (0,0)) then 1 else 0)=runOffset rs 1+1
      rw [List.getElem?_eq_getElem (show 1<rs.length by omega),Option.getD_some,if_pos hq1]
    have hw1 : sourceWitness row t B 1<(rowOrbit row (t+1)).size/2 := by
      rw [he1]
      exact hs1.1
    have hstable : A ((rowOrbit row (t+1)).col (sourceWitness row t B 1)) := by
      rw [he1]
      exact hs1.2
    have hpositive : 0<sourceWitness row t B 1 := by rw [he1];omega
    have hbefore:=(cell_slot_order row (t+1) 0 (sourceWitness row t B 1)
      (by omega) hw1 hpositive).2 (by
        intro he
        apply hhead1
        rw [he]
        exact hstable)
    have hinc:=qualified_pair_slot_increment row t B 1 hB
      (by change 1+1<rs.length;omega) hq1 hq2
    change cellSlot row (t+1) (sourceWitness row t B 1)+(3-rowOver row t)≤
      cellSlot row (t+1) (sourceWitness row t B 2) at hinc
    have hw:=witness_bound_order row t B hB
    have hw2:=hw.1 2 (by change 2<rs.length;omega)
    obtain ⟨hslot,_⟩:=cell_slot_spec row (t+1) (sourceWitness row t B 2) hw2
    have htSpec:=chosen_rle_spec (rowOrbit row (t+1)).word.pairs
    have htCount:=canonical_count_bound _ _
      (adjacentCount (rowOrbit row (t+1)).word.pairs) htSpec.1 htSpec.2 (by omega)
    rcases row_over_bit row t with hg|hg
    · rw [hg] at hinc
      omega
    · rw [hg] at hinc
      omega
  · omega

#print axioms two_cap_four_nonstable_heads_exclude_two_qualified_runs
end Fusion196.LiteralCapFourHeadPairObstruction

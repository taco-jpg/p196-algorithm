import LiteralQualifierCapFour

namespace Fusion196.LiteralCapFourFiveClockObstruction

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Fusion196.PrefixHorizon
open Fusion196.CanonicalRLEUnique Fusion196.LiteralCanonicalCountConcat Fusion196.LiteralMaximalCofinalRuns Fusion196.LiteralCofinalRightSkeleton Fusion196.LiteralQualifiedPairCount Fusion196.LiteralPartialQualifiedCap Fusion196.LiteralHeadExceptionDensity Fusion196.LiteralMirrorStock Fusion196.LiteralReversalSignature Fusion196.LiteralCenterEpisodeExit Fusion196.LiteralCenterSaturatedStable Fusion196.LiteralSaturatedGrowthHead Fusion196.LiteralActualBandQualification Native610.OppositeVirtual Native610.StableStockResize Native610.SeedHeader
open Native610.SixTemporalInterior (A)
open Fusion196.LiteralChainInterval Fusion196.LiteralOpposedAlternations Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LiteralQualifierCapFour

set_option autoImplicit false
set_option Elab.async false

/-- A genuine flat head6 row forces growth at its fourth successor.
All intermediate rows are the SAME original rowOrbit. In particular,
the third successor may be flat or growing; neither is assumed. -/
private theorem head_six_fourth_growth (row : Row) (t : Nat)
    (hh : (rowOrbit row t).col 0=6)
    (hg : rowOver row t=0) :
    rowOver row (t+4)=1 := by
  obtain ⟨b,hb,h1⟩:=row_flat_head_step (rowOrbit row t) hg
  change (rowOrbit row (t+1)).col 0=2*(rowOrbit row t).col 0+b at h1
  have h1bounds : 12≤(rowOrbit row (t+1)).col 0 ∧
      (rowOrbit row (t+1)).col 0≤13 := by omega
  have g1:=large_head_growth row (t+1) (by omega)
  have h2:=row_growth_head_step (rowOrbit row (t+1)) g1
  change (rowOrbit row (t+1+1)).col 0=
    (rowOrbit row (t+1)).col 0%10+1 at h2
  rw [show t+1+1=t+2 by omega] at h2
  have h2bounds : 3≤(rowOrbit row (t+2)).col 0 ∧
      (rowOrbit row (t+2)).col 0≤4 := by omega
  have g2:=small_head_flat row (t+2) (by omega)
  obtain ⟨d,hd,h3⟩:=row_flat_head_step (rowOrbit row (t+2)) g2
  change (rowOrbit row (t+2+1)).col 0=
    2*(rowOrbit row (t+2)).col 0+d at h3
  rw [show t+2+1=t+3 by omega] at h3
  have h3bounds : 6≤(rowOrbit row (t+3)).col 0 ∧
      (rowOrbit row (t+3)).col 0≤9 := by omega
  apply large_head_growth row (t+4)
  rcases row_over_bit row (t+3) with hflat|hgrow
  · obtain ⟨e,he,h4⟩:=row_flat_head_step (rowOrbit row (t+3)) hflat
    change (rowOrbit row (t+3+1)).col 0=
      2*(rowOrbit row (t+3)).col 0+e at h4
    rw [show t+3+1=t+4 by omega] at h4
    omega
  · have h9 : (rowOrbit row (t+3)).col 0=9 := by
      by_cases hsmall : (rowOrbit row (t+3)).col 0≤8
      · have hzero:=small_head_flat row (t+3) hsmall
        omega
      · omega
    have h4:=row_growth_head_step (rowOrbit row (t+3)) hgrow
    change (rowOrbit row (t+3+1)).col 0=
      (rowOrbit row (t+3)).col 0%10+1 at h4
    rw [show t+3+1=t+4 by omega,h9] at h4
    omega

/-- Two true full cap4 bounds and at least two initial qualifying
maximal stable runs force fourth-successor growth from a flat source.
No cap bound at the later rows, outside-stock bound, reservoir bound,
return, or persistence of the qualifying runs is assumed. -/
theorem two_cap_four_qualified_runs_force_fourth_growth
    (row : Row) (t B : Nat) (hB : 3≤B)
    (hq : 2≤(rowSignature row t B).length)
    (hcap0 : adjacentCount (fullCoefficients (rowOrbit row t).word)≤4)
    (hcap1 : adjacentCount (fullCoefficients (rowOrbit row (t+1)).word)≤4)
    (hflat : rowOver row t=0) :
    rowOver row (t+4)=1 := by
  have hh:=flat_cap_four_head_six row t B hB hq hcap0 hcap1 hflat
  exact head_six_fourth_growth row t hh hflat

/-- In a SAME original five-clock window01010, the first two true
full cap4 rows cannot start with two qualifying maximal stable runs.
The proof actually uses only the first and fifth flat clock values.
This applies to same-label distinct runs as well as opposite labels. -/
theorem five_clock_window_excludes_two_cap_four_qualified_runs
    (row : Row) (t B : Nat) (hB : 3≤B)
    (hcap0 : adjacentCount (fullCoefficients (rowOrbit row t).word)≤4)
    (hcap1 : adjacentCount (fullCoefficients (rowOrbit row (t+1)).word)≤4)
    (hclock : ∀ d,d<5 → rowOver row (t+d)=d%2) :
    (rowSignature row t B).length<2 := by
  have hflat : rowOver row t=0 := by
    simpa only [Nat.add_zero,Nat.zero_mod] using hclock 0 (by decide)
  have hlast : rowOver row (t+4)=0 := by
    simpa only [Nat.reduceMod] using hclock 4 (by decide)
  by_cases hq : 2≤(rowSignature row t B).length
  · have hg:=two_cap_four_qualified_runs_force_fourth_growth
      row t B hB hq hcap0 hcap1 hflat
    omega
  · omega

#print axioms two_cap_four_qualified_runs_force_fourth_growth
#print axioms five_clock_window_excludes_two_cap_four_qualified_runs

end Fusion196.LiteralCapFourFiveClockObstruction

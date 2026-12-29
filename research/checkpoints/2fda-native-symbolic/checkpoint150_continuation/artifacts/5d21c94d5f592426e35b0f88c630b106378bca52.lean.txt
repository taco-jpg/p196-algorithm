import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenBoundary
import P196.Actual196FourteenSourceEighteenModes

/-!
Attach the independent Eighteen mode analysis to the existing R26
actual-three-four-high obstruction. This removes only the source14
nongrowing boundary alternative, retaining the same actual witness,
all original ports, the growing arm, and all full forward maps.
The imported R26 proof is reused, not reproved or assumed as an axiom.
This attachment is separate from the frozen two-target independent run.
Independent review and strict compilation are pending.
-/
namespace Actual196FourteenSourceEighteenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The exceptional high-nine inverse cannot be this actual source. -/
theorem actual_six_nine_nine_nongrowing_boundary_zero
    (t K v b : Nat) (e : Nat → Nat)
    (hK : 5 ≤ K) (he : Canonical (orbit 196 t) e K)
    (ports : SixNineNineNongrowingPorts (columnSum e K) K v b) :
    b = 0 := by
  obtain ⟨hb,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hsource⟩ := ports
  by_contra hne
  have hbOne : b = 1 := by omega
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) hsource
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hsource
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hsource
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 4 at h1
  change columnSum e K 2 = 9+5*b at h2
  have hp : wordPrefix (columnSum e K) 3 = [3,4,14] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2] = [3,4,14]
    rw [h0,h1,h2,hbOne]
  exact actual_three_four_high_impossible t K 14 e hK (by decide) he hp

def SixNineNineRestrictedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((K = L ∧ SixNineNineNongrowingPorts (columnSum e K) K (1+r+4*c) 0) ∨
     (K+1 = L ∧ SixNineNineGrowingCases (columnSum e K) K r c))

theorem actual_six_nine_nine_restricted_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,9,1+r+4*c]) :
    SixNineNineRestrictedHistory t L r c d := by
  obtain ⟨e,K,he,hw,hcols,hmodes⟩ :=
    actual_six_nine_nine_incoming_history t L r c d hL hr hc hd hp
  refine ⟨e,K,he,hw,hcols,?_⟩
  rcases hmodes with hng | hg
  · obtain ⟨hKL,b,hports⟩ := hng
    have hb := actual_six_nine_nine_nongrowing_boundary_zero
      (t-1) K (1+r+4*c) b e (by omega) he hports
    rw [hb] at hports
    exact Or.inl ⟨hKL,hports⟩
  · exact Or.inr hg

/-- The restriction only removes the high boundary; it preserves the prior history. -/
theorem six_nine_nine_restriction_preserves_incoming_history
    (t L r c : Nat) (d : Nat → Nat)
    (history : SixNineNineRestrictedHistory t L r c d) :
    SixNineNineIncomingHistory t L r c d := by
  obtain ⟨e,K,he,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hw,hcols,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl ⟨hng.1,0,hng.2⟩
  · exact Or.inr hg

def TwelveEighteenRestrictedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c ∧
    SixNineNineRestrictedHistory (t-1) K r c e

theorem actual_twelve_eighteen_restricted_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenRestrictedHistory t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports⟩ :=
    actual_twelve_eighteen_eighteen_nongrowing_history t L r c d hL hr hc hd hp
  obtain ⟨_hr,_hc,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hep⟩ := hports
  have hnext := actual_six_nine_nine_restricted_history (t-1) K r c e
    (by omega) hr hc he hep
  exact ⟨e,K,he,hKL,hw,hcols,hports,hnext⟩

def TwelveEighteenZeroRestrictedHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixNineNineNongrowingPorts (columnSum f H) H (1+r) 0 ∧
      wordPrefix (columnSum f H) 4 = [3,4,9,10+r]

theorem actual_twelve_eighteen_zero_restricted_history
    (t L r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroRestrictedHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,b,hfports⟩ :=
    actual_twelve_eighteen_zero_continuation t L r d hL hr hd hp
  have hb := actual_six_nine_nine_nongrowing_boundary_zero
    ((t-1)-1) H (1+r) b f (by omega) hf hfports
  rw [hb] at hfports
  obtain ⟨_hb,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hfp⟩ := hfports
  have hhalf : (1+r-0)/2 = r := by omega
  have hsource : wordPrefix (columnSum f H) 4 = [3,4,9,10+r] := by
    simpa only [Nat.mul_zero,Nat.add_zero,hhalf] using hfp
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hsource⟩

theorem twelve_eighteen_zero_restriction_preserves_continuation
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenZeroRestrictedHistory t L r d) :
    TwelveEighteenZeroContinuation t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,_hsource⟩ := history
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,0,hfports⟩

#print axioms actual_six_nine_nine_nongrowing_boundary_zero
#print axioms actual_six_nine_nine_restricted_history
#print axioms six_nine_nine_restriction_preserves_incoming_history
#print axioms actual_twelve_eighteen_restricted_history
#print axioms actual_twelve_eighteen_zero_restricted_history
#print axioms twelve_eighteen_zero_restriction_preserves_continuation

end Actual196FourteenSourceEighteenRestriction

import P196.X07AdaptiveZeros.FrontPairBudget
import P196.X07AdaptiveZeros.FrontPairPotential
import P196.X07AdaptiveZeros.LivePotential

/-! The finite (7,17) two-cell potential on an actual adaptive zero gap.
The potential is clipped to zero when the gap is empty. Surviving
singletons use the zero-entry physical map; consumed singletons pay only
their actual one-cell loss. No source-span guard remains in the total law. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def frontPairWidthBoundary (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  frontPairWidthPotential (q 0) (q (p.1-1)) (q (p.1-2)) +
    frontPairWidthPotential (q 0) (q p.2) (q (p.2+1))

def liveFrontPairBoundaryPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  if p.1<p.2 then frontPairWidthBoundary q p else 0

def liveFrontPairGapPotential (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  liveFrontPairBoundaryPotential (iterPairs q L t).2 (gapBounds q L lo hi t)

private def signedFrontPairPotential (o p f : Nat) : Int :=
  (frontPairWidthPotential o p f : Int)

private theorem concrete_budget : FrontPairBudget 7 17 signedFrontPairPotential := by
  intro o p f d e ho ho18 hp hf hd he
  have h := front_pair_width_potential_step o p f d e ho ho18 hp hf hd he
  dsimp only at h
  dsimp only [signedFrontPairPotential]
  omega

private theorem boundary_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 2≤p.1) (hhi : p.2+1<L)
    (hspan : p.1+2≤p.2) (hr : Band q p.1 p.2 0) :
    14*gapLength p+frontPairWidthBoundary (nextColumns q L) (gapStep q L p) ≤
      14*gapLength (gapStep q L p)+frontPairWidthBoundary q p+34*carry q L := by
  have h := front_pair_budget_step 7 17 signedFrontPairPotential concrete_budget
    q L p ha hlo hhi hspan hr
  dsimp only [frontPairBoundaryPotential,signedFrontPairPotential] at h
  dsimp only [frontPairWidthBoundary,gapLength]
  omega

private theorem boundary_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2≤lo) (hhi : hi+1<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) (hb0 : carry q (L-hi)=0) :
    frontPairWidthBoundary (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontPairWidthBoundary q (lo,hi) := by
  have h := front_pair_budget_zero_entry 7 17 signedFrontPairPotential concrete_budget
    q L lo hi ha hlo hhi hpos hr hg ha0 hb0
  dsimp only [frontPairBoundaryPotential,signedFrontPairPotential] at h
  dsimp only [frontPairWidthBoundary]
  omega

private theorem live_pair_le_boundary (q : Nat → Nat) (p : Nat×Nat) :
    liveFrontPairBoundaryPotential q p≤frontPairWidthBoundary q p := by
  unfold liveFrontPairBoundaryPotential
  split <;> omega

private theorem empty_pair_data (q : Nat → Nat) (p : Nat×Nat) (he : ¬p.1<p.2) :
    gapLength p=0 ∧ liveFrontPairBoundaryPotential q p=0 := by
  refine ⟨?_,if_neg he⟩
  unfold gapLength
  omega

private theorem left_consuming_pair_bound (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2≤lo) (hhi : hi+1<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q lo=1) :
    14≤frontPairWidthBoundary q (lo,hi) := by
  have htop := carry_top q L ha
  have ho : q 0≤9 := by omega
  have hc : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have he := carry_pred q lo (by omega)
  have hb := front_pair_width_consuming_potential (q 0) (q (lo-1)) (q (lo-2))
    (carry q (lo-2)) ho (ha.2.2.1 (lo-1) (by omega))
    (ha.2.2.1 (lo-2) (by omega))
    (carry_bounded q L ha.2.2.1 (lo-2) (by omega)) (by rw [←hc,←he]; exact hentry)
  dsimp only [frontPairWidthBoundary]
  omega

private theorem right_consuming_pair_bound (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2≤lo) (hhi : hi+1<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q (L-hi)=1) :
    14≤frontPairWidthBoundary q (lo,hi) := by
  have htop := carry_top q L ha
  have ho : q 0≤9 := by omega
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have h := right_entry_carry q L (hi+1) ha hhi
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using h
  have he := right_entry_carry q L hi ha (by omega)
  have hb := front_pair_width_consuming_potential (q 0) (q hi) (q (hi+1))
    (carry q (L-hi-2)) ho (ha.2.2.1 hi (by omega))
    (ha.2.2.1 (hi+1) hhi)
    (carry_bounded q L ha.2.2.1 (L-hi-2) (by omega)) (by rw [←hc,←he]; exact hentry)
  dsimp only [frontPairWidthBoundary]
  omega

/-- Total actual gap accounting, with no source-span restriction. The
farther outside positions remain inside the source width while it is live. -/
theorem live_front_pair_potential_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 2≤p.1) (hhi : p.2+1<L)
    (hr : Band q p.1 p.2 0) :
    14*gapLength p+liveFrontPairBoundaryPotential (nextColumns q L) (gapStep q L p) ≤
      14*gapLength (gapStep q L p)+liveFrontPairBoundaryPotential q p+34*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hr ⊢
  have hloNext := gapStep_lower q L (lo,hi)
  have hhiNext := gapStep_upper q L (lo,hi)
  by_cases hpos : lo<hi
  · have hOldLive : liveFrontPairBoundaryPotential q (lo,hi)=frontPairWidthBoundary q (lo,hi) :=
      if_pos hpos
    by_cases hspan : lo+2≤hi
    · have hstep := boundary_step q L (lo,hi) ha hlo hhi hspan hr
      have hnext := live_pair_le_boundary (nextColumns q L) (gapStep q L (lo,hi))
      rw [hOldLive]
      omega
    · have hsingle : hi=lo+1 := by omega
      have hOldLength : gapLength (lo,hi)=1 := by unfold gapLength; dsimp only; omega
      have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      have haBit := carry_bounded q L ha.2.2.1 lo (by omega)
      have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
      by_cases hg : carry q L=0
      · by_cases ha1 : carry q lo=1
        · have hbound := left_consuming_pair_bound q L lo hi ha hlo hhi hpos hg ha1
          have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
            simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,ha1]
            omega
          obtain ⟨hNewLength,hNewLive⟩ :=
            empty_pair_data (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
          rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
          omega
        · have ha0 : carry q lo=0 := by omega
          by_cases hb1 : carry q (L-hi)=1
          · have hbound := right_consuming_pair_bound q L lo hi ha hlo hhi hpos hg hb1
            have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
              simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,hb1]
              omega
            obtain ⟨hNewLength,hNewLive⟩ :=
              empty_pair_data (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
            rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
            omega
          · have hb0 : carry q (L-hi)=0 := by omega
            have hstep := boundary_zero_entry q L lo hi ha hlo hhi hpos hr hg ha0 hb0
            have hsame : gapStep q L (lo,hi)=(lo,hi) := by simp [gapStep,hg,ha0,hb0]
            have hNewLive : liveFrontPairBoundaryPotential (nextColumns q L) (lo,hi)=
                frontPairWidthBoundary (nextColumns q L) (lo,hi) := if_pos hpos
            rw [hsame] at hstep ⊢
            rw [hOldLive,hNewLive,hg]
            omega
      · have hg1 : carry q L=1 := by omega
        have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
          simp only [gapStep,hg,if_false,Prod.fst,Prod.snd]
          omega
        obtain ⟨hNewLength,hNewLive⟩ :=
          empty_pair_data (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
        rw [hOldLength,hOldLive,hNewLength,hNewLive,hg1]
        omega
  · have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
      dsimp only at hloNext hhiNext
      omega
    obtain ⟨hOldLength,hOldLive⟩ := empty_pair_data q (lo,hi) hpos
    obtain ⟨hNewLength,hNewLive⟩ :=
      empty_pair_data (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
    rw [hOldLength,hOldLive,hNewLength,hNewLive]
    omega

/-- The total fourteen-versus-thirty-four charge telescopes along every
actual row, including all rows after the tracked gap has disappeared. -/
theorem live_front_pair_potential_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 2≤lo) (hhi : hi+1<L)
    (hr : Band q lo hi 0) :
    14*gapLength (lo,hi)+liveFrontPairGapPotential q L lo hi t+34*L ≤
      14*gapLength (gapBounds q L lo hi t)+liveFrontPairGapPotential q L lo hi 0+
        34*(iterPairs q L t).1 := by
  induction t with
  | zero => simp only [gapBounds,iterPairs] <;> omega
  | succ t ih =>
      have haCurrent := iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := live_front_pair_potential_step
        (iterPairs q L t).2 (iterPairs q L t).1 (gapBounds q L lo hi t)
        haCurrent (by omega) (by omega) hzeroCurrent
      change 14*gapLength (gapBounds q L lo hi t)+liveFrontPairGapPotential q L lo hi (t+1) ≤
        14*gapLength (gapBounds q L lo hi (t+1))+liveFrontPairGapPotential q L lo hi t+
          34*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      omega

#print axioms live_front_pair_potential_step
#print axioms live_front_pair_potential_trajectory
end X07AdaptiveZeros

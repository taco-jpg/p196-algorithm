import P196.X07AdaptiveZeros.FrontTripleBudget
import P196.X07AdaptiveZeros.LivePotential

/-! Total actual zero-gap accounting from an abstract natural-valued
three-cell finite budget. The boundary potential vanishes once the gap is
empty. Surviving singletons use only the actual zero-entry adapter;
consumed singletons use the source charge, not an invalid emission map. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def liveFrontTripleBoundaryPotential (H : Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  if p.1<p.2 then frontTripleBoundaryPotential H q p else 0

def liveFrontTripleGapPotential (H : Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  liveFrontTripleBoundaryPotential H (iterPairs q L t).2 (gapBounds q L lo hi t)

private theorem live_triple_le_boundary (H : Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) :
    liveFrontTripleBoundaryPotential H q p≤frontTripleBoundaryPotential H q p := by
  unfold liveFrontTripleBoundaryPotential
  split <;> omega

private theorem empty_triple_data (H : Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) (he : ¬p.1<p.2) :
    gapLength p=0 ∧ liveFrontTripleBoundaryPotential H q p=0 := by
  refine ⟨?_,if_neg he⟩
  unfold gapLength
  omega

/-- The finite three-versus-seven bound yields a total six-versus-fourteen
actual gap charge, including singleton consumption and every empty row. -/
theorem live_front_triple_potential_step
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 3≤p.1) (hhi : p.2+2<L)
    (hr : Band q p.1 p.2 0) :
    6*gapLength p+liveFrontTripleBoundaryPotential H (nextColumns q L) (gapStep q L p) ≤
      6*gapLength (gapStep q L p)+liveFrontTripleBoundaryPotential H q p+14*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hr ⊢
  have hloNext := gapStep_lower q L (lo,hi)
  have hhiNext := gapStep_upper q L (lo,hi)
  by_cases hpos : lo<hi
  · have hOldLive : liveFrontTripleBoundaryPotential H q (lo,hi)=
        frontTripleBoundaryPotential H q (lo,hi) := if_pos hpos
    by_cases hspan : lo+2≤hi
    · have hstep := front_triple_budget_step H hbudget q L (lo,hi) ha hlo hhi hspan hr
      have hnext := live_triple_le_boundary H (nextColumns q L) (gapStep q L (lo,hi))
      rw [hOldLive]
      dsimp only [gapLength]
      omega
    · have hsingle : hi=lo+1 := by omega
      have hOldLength : gapLength (lo,hi)=1 := by unfold gapLength; dsimp only; omega
      have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      have haBit := carry_bounded q L ha.2.2.1 lo (by omega)
      have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
      by_cases hg : carry q L=0
      · by_cases ha1 : carry q lo=1
        · have hbound := front_triple_left_consuming_bound H hbudget q L lo hi
            ha hlo hhi hpos hg ha1
          have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
            simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,ha1]
            omega
          obtain ⟨hNewLength,hNewLive⟩ :=
            empty_triple_data H (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
          rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
          omega
        · have ha0 : carry q lo=0 := by omega
          by_cases hb1 : carry q (L-hi)=1
          · have hbound := front_triple_right_consuming_bound H hbudget q L lo hi
              ha hlo hhi hpos hg hb1
            have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
              simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,hb1]
              omega
            obtain ⟨hNewLength,hNewLive⟩ :=
              empty_triple_data H (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
            rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
            omega
          · have hb0 : carry q (L-hi)=0 := by omega
            have hstep := front_triple_budget_zero_entry H hbudget q L lo hi
              ha hlo hhi hpos hr hg ha0 hb0
            have hsame : gapStep q L (lo,hi)=(lo,hi) := by simp [gapStep,hg,ha0,hb0]
            have hNewLive : liveFrontTripleBoundaryPotential H (nextColumns q L) (lo,hi)=
                frontTripleBoundaryPotential H (nextColumns q L) (lo,hi) := if_pos hpos
            rw [hsame] at hstep ⊢
            rw [hOldLive,hNewLive,hg]
            omega
      · have hg1 : carry q L=1 := by omega
        have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
          simp only [gapStep,hg,if_false,Prod.fst,Prod.snd]
          omega
        obtain ⟨hNewLength,hNewLive⟩ :=
          empty_triple_data H (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
        rw [hOldLength,hOldLive,hNewLength,hNewLive,hg1]
        omega
  · have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
      dsimp only at hloNext hhiNext
      omega
    obtain ⟨hOldLength,hOldLive⟩ := empty_triple_data H q (lo,hi) hpos
    obtain ⟨hNewLength,hNewLive⟩ :=
      empty_triple_data H (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
    rw [hOldLength,hOldLive,hNewLength,hNewLive]
    omega

/-- The total law telescopes along every actual row. The initial margins
persist because the lower gap endpoint increases, the upper endpoint
decreases, and the actual width never decreases. -/
theorem live_front_triple_potential_trajectory
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L)
    (hr : Band q lo hi 0) :
    6*gapLength (lo,hi)+liveFrontTripleGapPotential H q L lo hi t+14*L ≤
      6*gapLength (gapBounds q L lo hi t)+liveFrontTripleGapPotential H q L lo hi 0+
        14*(iterPairs q L t).1 := by
  induction t with
  | zero => simp only [gapBounds,iterPairs] <;> omega
  | succ t ih =>
      have haCurrent := CarryHistory.iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := live_front_triple_potential_step H hbudget
        (iterPairs q L t).2 (iterPairs q L t).1 (gapBounds q L lo hi t)
        haCurrent (by omega) (by omega) hzeroCurrent
      change 6*gapLength (gapBounds q L lo hi t)+
          liveFrontTripleGapPotential H q L lo hi (t+1) ≤
        6*gapLength (gapBounds q L lo hi (t+1))+
          liveFrontTripleGapPotential H q L lo hi t+
          14*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      omega

#print axioms live_front_triple_potential_step
#print axioms live_front_triple_potential_trajectory
end X07AdaptiveZeros

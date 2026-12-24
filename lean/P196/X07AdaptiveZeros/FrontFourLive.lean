import P196.X07AdaptiveZeros.FrontFourBudget
import P196.X07AdaptiveZeros.LivePotential

/-! Total physical zero-gap accounting for any finite budget on the outer
two and frontier four coefficients. The potential is zero after the gap
is exhausted. Surviving singletons use the accepted zero-entry maps;
consumed singletons use only the pure source inequalities and the
nonnegativity of their pure successor potentials. No invalid consumed-
singleton four-tuple identity is assumed. The proof follows the accepted
FrontTripleLive accounting mechanism, with general natural weights and
the additional retained state carried by FrontFourBudget. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def liveFrontFourBoundaryPotential
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  if p.1<p.2 then frontFourBoundaryPotential F q p else 0

def liveFrontFourGapPotential
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  liveFrontFourBoundaryPotential F (iterPairs q L t).2 (gapBounds q L lo hi t)

private theorem live_four_le_boundary
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) :
    liveFrontFourBoundaryPotential F q p≤frontFourBoundaryPotential F q p := by
  unfold liveFrontFourBoundaryPotential
  split <;> omega

private theorem empty_four_data
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) (he : ¬p.1<p.2) :
    gapLength p=0 ∧ liveFrontFourBoundaryPotential F q p=0 := by
  refine ⟨?_,if_neg he⟩
  unfold gapLength
  omega

/-- Every actual step satisfies the weighted law, with no positive-span
or minimum-gap-length hypothesis. Empty rows are included. -/
theorem live_front_four_potential_step (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 4≤p.1) (hhi : p.2+3<L)
    (hr : Band q p.1 p.2 0) :
    weight*(2*gapLength p) +
      liveFrontFourBoundaryPotential F (nextColumns q L) (gapStep q L p) ≤
      weight*(2*gapLength (gapStep q L p)) +
        liveFrontFourBoundaryPotential F q p+(allowance+allowance)*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hr ⊢
  have hloNext := gapStep_lower q L (lo,hi)
  have hhiNext := gapStep_upper q L (lo,hi)
  by_cases hpos : lo<hi
  · have hOldLive : liveFrontFourBoundaryPotential F q (lo,hi)=
        frontFourBoundaryPotential F q (lo,hi) := if_pos hpos
    by_cases hspan : lo+2≤hi
    · have hstep := front_four_budget_step weight allowance F hbudget
        q L (lo,hi) ha hlo hhi hspan hr
      have hnext := live_four_le_boundary F (nextColumns q L) (gapStep q L (lo,hi))
      rw [hOldLive]
      dsimp only [gapLength] at hstep ⊢
      omega
    · have hsingle : hi=lo+1 := by omega
      have hOldLength : gapLength (lo,hi)=1 := by
        unfold gapLength
        dsimp only
        omega
      have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      have haBit := carry_bounded q L ha.2.2.1 lo (by omega)
      have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
      by_cases hg : carry q L=0
      · by_cases ha1 : carry q lo=1
        · have hbound := front_four_left_consuming_bound weight allowance F hbudget
            q L lo hi ha hlo hhi hpos hg ha1
          have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
            simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,ha1]
            omega
          obtain ⟨hNewLength,hNewLive⟩ :=
            empty_four_data F (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
          rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
          omega
        · have ha0 : carry q lo=0 := by omega
          by_cases hb1 : carry q (L-hi)=1
          · have hbound := front_four_right_consuming_bound weight allowance F hbudget
              q L lo hi ha hlo hhi hpos hg hb1
            have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
              simp only [gapStep,hg,if_true,Prod.fst,Prod.snd,hb1]
              omega
            obtain ⟨hNewLength,hNewLive⟩ :=
              empty_four_data F (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
            rw [hOldLength,hOldLive,hNewLength,hNewLive,hg]
            omega
          · have hb0 : carry q (L-hi)=0 := by omega
            have hstep := front_four_budget_zero_entry weight allowance F hbudget
              q L lo hi ha hlo hhi hpos hr hg ha0 hb0
            have hsame : gapStep q L (lo,hi)=(lo,hi) := by
              simp [gapStep,hg,ha0,hb0]
            have hNewLive : liveFrontFourBoundaryPotential F (nextColumns q L) (lo,hi)=
                frontFourBoundaryPotential F (nextColumns q L) (lo,hi) := if_pos hpos
            rw [hsame] at hstep ⊢
            rw [hOldLive,hNewLive,hg]
            omega
      · have hg1 : carry q L=1 := by omega
        have hbound := front_four_overflow_consuming_bound weight allowance F hbudget
          q L lo hi ha hlo hhi hpos hg1
        have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
          simp only [gapStep,hg,if_false,Prod.fst,Prod.snd]
          omega
        obtain ⟨hNewLength,hNewLive⟩ :=
          empty_four_data F (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
        rw [hOldLength,hOldLive,hNewLength,hNewLive,hg1]
        omega
  · have hEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
      dsimp only at hloNext hhiNext
      omega
    obtain ⟨hOldLength,hOldLive⟩ := empty_four_data F q (lo,hi) hpos
    obtain ⟨hNewLength,hNewLive⟩ :=
      empty_four_data F (nextColumns q L) (gapStep q L (lo,hi)) hEmpty
    rw [hOldLength,hOldLive,hNewLength,hNewLive]
    omega

/-- The total law telescopes against the actual width. The initial
spatial margins persist under inward endpoints and nondecreasing width.
No assumption is made about the number of future consuming steps. -/
theorem live_front_four_potential_trajectory (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hr : Band q lo hi 0) :
    weight*(2*gapLength (lo,hi)) +
      liveFrontFourGapPotential F q L lo hi t+(allowance+allowance)*L ≤
      weight*(2*gapLength (gapBounds q L lo hi t)) +
        liveFrontFourGapPotential F q L lo hi 0+
          (allowance+allowance)*(iterPairs q L t).1 := by
  induction t with
  | zero => simp only [gapBounds,iterPairs] <;> omega
  | succ t ih =>
      have haCurrent := CarryHistory.iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := live_front_four_potential_step weight allowance F hbudget
        (iterPairs q L t).2 (iterPairs q L t).1 (gapBounds q L lo hi t)
        haCurrent (by omega) (by omega) hzeroCurrent
      change weight*(2*gapLength (gapBounds q L lo hi t)) +
          liveFrontFourGapPotential F q L lo hi (t+1) ≤
        weight*(2*gapLength (gapBounds q L lo hi (t+1))) +
          liveFrontFourGapPotential F q L lo hi t +
            (allowance+allowance)*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      have hwidthCharge := congrArg (fun n : Nat => (allowance+allowance)*n) hwidthNext
      simp only [Nat.mul_add] at hwidthCharge
      omega

#print axioms live_front_four_potential_step
#print axioms live_front_four_potential_trajectory
end X07AdaptiveZeros

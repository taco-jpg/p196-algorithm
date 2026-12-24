import P196.X07AdaptiveZeros.Trajectory
import P196.X07AdaptiveZeros.Front

/-! A telescoping estimate for the two actual outside coefficients of a
zero interval. The source span restriction concerns only rows before the
requested horizon. In particular, the last step may consume the gap. All
width increments below are terminal carries of the complete actual word. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def boundaryPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  frontPotential (q (p.1-1))+frontPotential (q p.2)

def gapPotential (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  boundaryPotential (iterPairs q L t).2 (gapBounds q L lo hi t)

/-- Each inward boundary move costs four potential units. At an overflow
the low boundary translates once, and both scalar potentials are
nonincreasing. At a nonoverflow their total allowance is two. -/
theorem gap_potential_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 1≤p.1) (hhi : p.2<L)
    (hspan : p.1+2≤p.2) (hr : Band q p.1 p.2 0) :
    4*(gapStep q L p).1+4*p.2+
        boundaryPotential (nextColumns q L) (gapStep q L p)≤
      4*p.1+4*(gapStep q L p).2+boundaryPotential q p+2+2*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hspan hr ⊢
  have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  have hpLeft := ha.2.2.1 (lo-1) (by omega)
  have hpRight := ha.2.2.1 hi hhi
  have hdLeft := carry_bounded q L ha.2.2.1 (lo-1) (by omega)
  have hdRight := carry_bounded q L ha.2.2.1 (L-hi-1) (by omega)
  have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hleftEntry := carry_pred q lo (by omega)
  have hrightEntry := right_entry_carry q L hi ha hhi
  have hleft := front_potential_step (carry q L) (q (lo-1))
    (carry q (lo-1)) hgBit hpLeft hdLeft
  have hright := front_potential_step (carry q L) (q hi)
    (carry q (L-hi-1)) hgBit hpRight hdRight
  simp only [boundaryPotential]
  rw [left_front_transition q L lo hi ha hlo hhi hspan hr,
    right_front_transition q L lo hi ha hlo hhi hspan hr]
  by_cases hg : carry q L=0
  · simp only [hg,if_true,Nat.sub_zero,←hleftEntry,←hrightEntry] at hleft hright
    simp only [gapStep,hg,if_true,Prod.fst,Prod.snd]
    omega
  · have hg1 : carry q L=1 := by omega
    simp only [hg1,if_neg (by decide : (1 : Nat)≠0),Nat.sub_self,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero] at hleft hright
    simp only [gapStep,hg1,if_neg (by decide : (1 : Nat)≠0),Prod.fst,Prod.snd]
    omega

/-- Actual-history accounting without truncated subtraction. The extra
width on the right is exactly the accumulated actual overflow count.
No independent boundary ports or carry itinerary occur in this bound. -/
theorem gap_potential_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0)
    (hspan : ∀ j, j<t →
      (gapBounds q L lo hi j).1+2≤(gapBounds q L lo hi j).2) :
    4*(gapBounds q L lo hi t).1+4*hi+
        gapPotential q L lo hi t+2*L≤
      4*lo+4*(gapBounds q L lo hi t).2+gapPotential q L lo hi 0+
        2*t+2*(iterPairs q L t).1 := by
  revert hspan
  induction t with
  | zero =>
      intro _
      simp only [gapBounds,iterPairs,Nat.mul_zero,Nat.add_zero] <;> omega
  | succ t ih =>
      intro hspan
      have hprevious := ih (by
        intro j hj
        exact hspan j (by omega))
      have haCurrent := iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := gap_potential_step (iterPairs q L t).2 (iterPairs q L t).1
        (gapBounds q L lo hi t) haCurrent (by omega) (by omega)
        (hspan t (by omega)) hzeroCurrent
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      change 4*(gapBounds q L lo hi (t+1)).1+
          4*(gapBounds q L lo hi t).2+gapPotential q L lo hi (t+1)≤
        4*(gapBounds q L lo hi t).1+4*(gapBounds q L lo hi (t+1)).2+
          gapPotential q L lo hi t+2+
            2*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      omega

#print axioms gap_potential_step
#print axioms gap_potential_trajectory
end X07AdaptiveZeros

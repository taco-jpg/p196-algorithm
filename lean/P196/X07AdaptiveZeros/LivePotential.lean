import P196.X07AdaptiveZeros.TemporalPotential

/-! A potential that vanishes after the tracked zero interval is exhausted.
The existing two-cell front law is reused for spans at least two. A live
singleton is handled directly: no outside-emission identity is used when
both nonoverflow entry carries are one. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

def gapLength (p : Nat×Nat) : Nat := p.2-p.1

def liveBoundaryPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  if p.1<p.2 then boundaryPotential q p else 0

private theorem live_le_boundary (q : Nat → Nat) (p : Nat×Nat) :
    liveBoundaryPotential q p≤boundaryPotential q p := by
  unfold liveBoundaryPotential
  split <;> omega

private theorem empty_gap_data (q : Nat → Nat) (p : Nat×Nat)
    (he : ¬p.1<p.2) : gapLength p=0 ∧ liveBoundaryPotential q p=0 := by
  constructor
  · unfold gapLength
    omega
  · exact if_neg he

/-- The two zero-entry branches of the actual front emission hold for
every positive span, including a singleton. Only the complete word's
computed carries are used here. -/
private theorem surviving_fronts (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L) (hpos : lo<hi)
    (hr : Band q lo hi 0) (hg : carry q L=0)
    (ha0 : carry q lo=0) (hb0 : carry q (L-hi)=0) :
    nextColumns q L (lo-1)=frontStep 0 (q (lo-1)) (carry q (lo-1)) ∧
      nextColumns q L hi=frontStep 0 (q hi) (carry q (L-hi-1)) := by
  have hm := band_mirror q L lo hi 0 ha (by omega) hr
  have hcarryEnd : carry q hi=0 := by
    have hz := carry_after_constant q L 0 (hi-1) ha (Or.inl rfl)
      (by omega) (hr (hi-1) (by omega) (by omega))
    simpa only [show hi-1+1=hi by omega,reset_zero] using hz
  have hmirrorEnd : carry q (L-lo)=0 := by
    have hz := carry_after_constant q L 0 (L-lo-1) ha (Or.inl rfl)
      (by omega) (hm (L-lo-1) (by omega) (by omega))
    simpa only [show L-lo-1+1=L-lo by omega,reset_zero] using hz
  have hleftEntry := carry_pred q lo (by omega)
  have hrightEntry := right_entry_carry q L hi ha hhi
  have hleftQuot : (q (lo-1)+carry q (lo-1))/10=0 := by
    rw [←hleftEntry]
    exact ha0
  have hrightQuot : (q hi+carry q (L-hi-1))/10=0 := by
    rw [←hrightEntry]
    exact hb0
  constructor
  · have he := next_no_overflow q L (lo-1) ha hg (by omega)
    rw [show L-1-(lo-1)=L-lo by omega,hmirrorEnd] at he
    simpa [frontStep,hleftQuot] using he
  · have he := next_no_overflow q L hi ha hg hhi
    rw [hcarryEnd,show L-1-hi=L-hi-1 by omega] at he
    have he' : nextColumns q L hi=
        (q hi+carry q (L-hi-1))%10+q hi%10 := by
      simp only [Nat.add_zero] at he
      omega
    simpa [frontStep,hrightQuot] using he'

/-- A total one-step bound, including singleton consumption and all later
empty rows. A consumed singleton pays only its actual length one; an
inverted pair of descendant endpoints does not count as extra erosion. -/
theorem live_gap_potential_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 1≤p.1) (hhi : p.2<L)
    (hr : Band q p.1 p.2 0) :
    4*gapLength p+liveBoundaryPotential (nextColumns q L) (gapStep q L p)≤
      4*gapLength (gapStep q L p)+liveBoundaryPotential q p+2+2*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hr ⊢
  have hloNext := gapStep_lower q L (lo,hi)
  have hhiNext := gapStep_upper q L (lo,hi)
  by_cases hpos : lo<hi
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have haBit := carry_bounded q L ha.2.2.1 lo (by omega)
    have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
    have hOldLive : liveBoundaryPotential q (lo,hi)=boundaryPotential q (lo,hi) :=
      if_pos hpos
    by_cases hspan : lo+2≤hi
    · have hstep := gap_potential_step q L (lo,hi) ha hlo hhi hspan hr
      have hnextOrder : (gapStep q L (lo,hi)).1≤(gapStep q L (lo,hi)).2 := by
        unfold gapStep
        split <;> simp only <;> omega
      have hnextLive := live_le_boundary (nextColumns q L) (gapStep q L (lo,hi))
      rw [hOldLive]
      unfold gapLength
      omega
    · have hsingle : hi=lo+1 := by omega
      have hOldLength : gapLength (lo,hi)=1 := by
        unfold gapLength
        omega
      by_cases hg : carry q L=0
      · have hpLeft := ha.2.2.1 (lo-1) (by omega)
        have hpRight := ha.2.2.1 hi hhi
        have hdLeft := carry_bounded q L ha.2.2.1 (lo-1) (by omega)
        have hdRight := carry_bounded q L ha.2.2.1 (L-hi-1) (by omega)
        have hleftEntry := carry_pred q lo (by omega)
        have hrightEntry := right_entry_carry q L hi ha hhi
        have hleft := front_potential_step (carry q L) (q (lo-1))
          (carry q (lo-1)) hgBit hpLeft hdLeft
        have hright := front_potential_step (carry q L) (q hi)
          (carry q (L-hi-1)) hgBit hpRight hdRight
        simp only [hg,if_true,Nat.sub_zero,←hleftEntry,←hrightEntry] at hleft hright
        by_cases hentries : carry q lo=0 ∧ carry q (L-hi)=0
        · have hsame : gapStep q L (lo,hi)=(lo,hi) := by
            simp [gapStep,hg,hentries.1,hentries.2]
          have hfront := surviving_fronts q L lo hi ha hlo hhi hpos hr hg
            hentries.1 hentries.2
          rw [hsame]
          simp only [liveBoundaryPotential,hpos,if_true,boundaryPotential]
          rw [hfront.1,hfront.2]
          omega
        · have hconsume : carry q lo=1 ∨ carry q (L-hi)=1 := by omega
          have hnextEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
            simp only [gapStep,hg,if_true]
            rcases hconsume with h | h <;> omega
          obtain ⟨hNextLength,hNextLive⟩ :=
            empty_gap_data (nextColumns q L) (gapStep q L (lo,hi)) hnextEmpty
          have hpaid : 4≤boundaryPotential q (lo,hi)+2 := by
            change 4≤frontPotential (q (lo-1))+frontPotential (q hi)+2
            rcases hconsume with h | h <;> omega
          rw [hOldLength,hNextLength,hNextLive,hOldLive,hg]
          omega
      · have hg1 : carry q L=1 := by omega
        have hnextEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by
          simp only [gapStep,hg,if_false]
          omega
        obtain ⟨hNextLength,hNextLive⟩ :=
          empty_gap_data (nextColumns q L) (gapStep q L (lo,hi)) hnextEmpty
        rw [hOldLength,hNextLength,hNextLive,hOldLive,hg1]
        omega
  · have hnextEmpty : ¬(gapStep q L (lo,hi)).1<(gapStep q L (lo,hi)).2 := by omega
    obtain ⟨hOldLength,hOldLive⟩ := empty_gap_data q (lo,hi) hpos
    obtain ⟨hNextLength,hNextLive⟩ :=
      empty_gap_data (nextColumns q L) (gapStep q L (lo,hi)) hnextEmpty
    rw [hOldLength,hOldLive,hNextLength,hNextLive]
    omega

#print axioms live_gap_potential_step
end X07AdaptiveZeros

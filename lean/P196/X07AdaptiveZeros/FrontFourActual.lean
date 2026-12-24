import P196.X07AdaptiveZeros.FrontTripleActual
import P196.X07AdaptiveZeros.FrontFourModel
import P196.X07AdaptiveZeros.OuterTwoActual

/-! Actual four-column windows outside a zero band. The existing triple
identities supply the first three outputs; only the fourth emission is
new. That fourth-coordinate identity already holds for any positive
source span. The full windows require span at least two, and allow an
empty descendant. The existing outer-two projection supplies the shared
physical clock and its own actual inner carry. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

/-- The finite four-cell erasure test is the actual carry entering the
left endpoint. No zero-band premise is needed for this identity. -/
theorem left_front_four_entry (q : Nat → Nat) (lo : Nat) (hlo : 4≤lo) :
    (q (lo-1)+(q (lo-2)+(q (lo-3)+
      (q (lo-4)+carry q (lo-4))/10)/10)/10)/10=carry q lo := by
  rw [carry_pred q lo (by omega),
    carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega,
    carry_pred q (lo-2) (by omega),show lo-2-1=lo-3 by omega,
    carry_pred q (lo-3) (by omega),show lo-3-1=lo-4 by omega]

/-- The right erasure test uses the reflected actual carry cascade. -/
theorem right_front_four_entry (q : Nat → Nat) (L hi : Nat)
    (ha : Admissible L q) (hhi : hi+3<L) :
    (q hi+(q (hi+1)+(q (hi+2)+
      (q (hi+3)+carry q (L-hi-4))/10)/10)/10)/10=carry q (L-hi) := by
  have hv : carry q (L-hi-3)=(q (hi+3)+carry q (L-hi-4))/10 := by
    have hh := right_entry_carry q L (hi+3) ha hhi
    simpa only [show L-(hi+3)=L-hi-3 by omega,
      show L-hi-3-1=L-hi-4 by omega] using hh
  have he : carry q (L-hi-2)=(q (hi+2)+carry q (L-hi-3))/10 := by
    have hh := right_entry_carry q L (hi+2) ha (by omega)
    simpa only [show L-(hi+2)=L-hi-2 by omega,
      show L-hi-2-1=L-hi-3 by omega] using hh
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have hh := right_entry_carry q L (hi+1) ha (by omega)
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using hh
  rw [←hv,←he,←hc,←right_entry_carry q L hi ha (by omega)]

theorem left_front_fourth_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hpos : lo<hi) (hr : Band q lo hi 0) :
    nextColumns q L ((gapStep q L (lo,hi)).1-4)=
      FrontFourCycle.frontFourthStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (q (lo-4)) (carry q (lo-4)) := by
  have hv : carry q (lo-3)=(q (lo-4)+carry q (lo-4))/10 := by
    rw [carry_pred q (lo-3) (by omega),show lo-3-1=lo-4 by omega]
  have he : carry q (lo-2)=(q (lo-3)+carry q (lo-3))/10 := by
    rw [carry_pred q (lo-2) (by omega),show lo-2-1=lo-3 by omega]
  have hc : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have hb := carry_pred q lo (by omega)
  have hbBit := carry_bounded q L ha.2.2.1 lo (by omega)
  have hmirror : carry q (L-lo)=0 := by
    have hh := right_entry_carry q L lo ha (by omega)
    have hbit := carry_bounded q L ha.2.2.1 (L-lo-1) (by omega)
    rw [hr lo (Nat.le_refl _) hpos] at hh
    omega
  have hs1 : q (L-lo)=q (lo-1) := by
    have hh := ha.2.2.2.1 (lo-1) (by omega)
    rw [show L-1-(lo-1)=L-lo by omega] at hh
    exact hh.symm
  have hs2 : q (L-lo+1)=q (lo-2) := by
    have hh := ha.2.2.2.1 (lo-2) (by omega)
    rw [show L-1-(lo-2)=L-lo+1 by omega] at hh
    exact hh.symm
  have hs3 : q (L-lo+2)=q (lo-3) := by
    have hh := ha.2.2.2.1 (lo-3) (by omega)
    rw [show L-1-(lo-3)=L-lo+2 by omega] at hh
    exact hh.symm
  have hafter1 : carry q (L-lo+1)=q (lo-1)/10 := by
    simp only [carry,hmirror,hs1,Nat.add_zero]
  have hafter2 : carry q (L-lo+2)=(q (lo-2)+q (lo-1)/10)/10 := by
    rw [carry_pred q (L-lo+2) (by omega),
      show L-lo+2-1=L-lo+1 by omega,hs2,hafter1]
  have hafter3 : carry q (L-lo+3)=
      (q (lo-3)+(q (lo-2)+q (lo-1)/10)/10)/10 := by
    rw [carry_pred q (L-lo+3) (by omega),
      show L-lo+3-1=L-lo+2 by omega,hs3,hafter2]
  by_cases hg : carry q L=0
  · by_cases hb1 : carry q lo=1
    · have hidx : (gapStep q L (lo,hi)).1-4=lo-3 := by
        simp [gapStep,hg,hb1] <;> omega
      rw [hidx]
      have hn := next_no_overflow q L (lo-3) ha hg (by omega)
      rw [show L-1-(lo-3)=L-lo+2 by omega,hafter2] at hn
      simpa [FrontFourCycle.frontFourthStep,←hv,←he,←hc,←hb,hg,hb1] using hn
    · have hb0 : carry q lo=0 := by omega
      have hidx : (gapStep q L (lo,hi)).1-4=lo-4 := by simp [gapStep,hg,hb0]
      rw [hidx]
      have hn := next_no_overflow q L (lo-4) ha hg (by omega)
      rw [show L-1-(lo-4)=L-lo+3 by omega,hafter3] at hn
      simpa [FrontFourCycle.frontFourthStep,←hv,←he,←hc,←hb,hg,hb0] using hn
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    have hidx : (gapStep q L (lo,hi)).1-4=lo-3 := by
      simp [gapStep,hg] <;> omega
    rw [hidx]
    have hn := next_overflow_pos q L (lo-3) ha hg1 (by omega) (by omega)
    rw [show lo-3-1=lo-4 by omega,
      show L-(lo-3)=L-lo+3 by omega,hafter3] at hn
    simpa [FrontFourCycle.frontFourthStep,←hv,hg] using hn

theorem right_front_fourth_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hpos : lo<hi) (hr : Band q lo hi 0) :
    nextColumns q L ((gapStep q L (lo,hi)).2+3)=
      FrontFourCycle.frontFourthStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (q (hi+3)) (carry q (L-hi-4)) := by
  have hv : carry q (L-hi-3)=(q (hi+3)+carry q (L-hi-4))/10 := by
    have hh := right_entry_carry q L (hi+3) ha hhi
    simpa only [show L-(hi+3)=L-hi-3 by omega,
      show L-hi-3-1=L-hi-4 by omega] using hh
  have he : carry q (L-hi-2)=(q (hi+2)+carry q (L-hi-3))/10 := by
    have hh := right_entry_carry q L (hi+2) ha (by omega)
    simpa only [show L-(hi+2)=L-hi-2 by omega,
      show L-hi-2-1=L-hi-3 by omega] using hh
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have hh := right_entry_carry q L (hi+1) ha (by omega)
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using hh
  have hb := right_entry_carry q L hi ha (by omega)
  have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hzero : carry q hi=0 := by
    have hh := carry_after_constant q L 0 (hi-1) ha (Or.inl rfl) (by omega)
      (hr (hi-1) (by omega) (by omega))
    simpa only [show hi-1+1=hi by omega,reset_zero] using hh
  have hafter1 : carry q (hi+1)=q hi/10 := by
    simp only [carry,hzero,Nat.add_zero]
  have hafter2 : carry q (hi+2)=(q (hi+1)+q hi/10)/10 := by
    rw [carry_pred q (hi+2) (by omega),show hi+2-1=hi+1 by omega,hafter1]
  have hafter3 : carry q (hi+3)=(q (hi+2)+(q (hi+1)+q hi/10)/10)/10 := by
    rw [carry_pred q (hi+3) (by omega),show hi+3-1=hi+2 by omega,hafter2]
  by_cases hg : carry q L=0
  · by_cases hb1 : carry q (L-hi)=1
    · have hidx : (gapStep q L (lo,hi)).2+3=hi+2 := by
        simp [gapStep,hg,hb1] <;> omega
      rw [hidx]
      have hn := next_no_overflow q L (hi+2) ha hg (by omega)
      rw [hafter2,show L-1-(hi+2)=L-hi-3 by omega] at hn
      have hn' : nextColumns q L (hi+2)=
          (q (hi+2)+carry q (L-hi-3))%10+
            (q (hi+2)+(q (hi+1)+q hi/10)/10)%10 := by omega
      simpa [FrontFourCycle.frontFourthStep,←hv,←he,←hc,←hb,hg,hb1] using hn'
    · have hb0 : carry q (L-hi)=0 := by omega
      have hidx : (gapStep q L (lo,hi)).2+3=hi+3 := by simp [gapStep,hg,hb0]
      rw [hidx]
      have hn := next_no_overflow q L (hi+3) ha hg hhi
      rw [hafter3,show L-1-(hi+3)=L-hi-4 by omega] at hn
      have hn' : nextColumns q L (hi+3)=
          (q (hi+3)+carry q (L-hi-4))%10+
            (q (hi+3)+(q (hi+2)+(q (hi+1)+q hi/10)/10)/10)%10 := by omega
      simpa [FrontFourCycle.frontFourthStep,←hv,←he,←hc,←hb,hg,hb0] using hn'
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    have hidx : (gapStep q L (lo,hi)).2+3=hi+3 := by simp [gapStep,hg]
    rw [hidx]
    have hn := next_overflow_pos q L (hi+3) ha hg1 (by omega) hhi
    rw [hafter3,show hi+3-1=hi+2 by omega,
      show L-(hi+3)=L-hi-3 by omega] at hn
    have hn' : nextColumns q L (hi+3)=
        (q (hi+2)+carry q (L-hi-3))%10+
          (q (hi+3)+(q (hi+2)+(q (hi+1)+q hi/10)/10)/10)%10 := by omega
    simpa [FrontFourCycle.frontFourthStep,←hv,hg] using hn'

theorem left_front_four_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2),
      nextColumns q L ((gapStep q L (lo,hi)).1-3),
      nextColumns q L ((gapStep q L (lo,hi)).1-4)) =
      FrontFourCycle.frontFourStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (q (lo-4)) (carry q (lo-4)) := by
  have hv : carry q (lo-3)=(q (lo-4)+carry q (lo-4))/10 := by
    rw [carry_pred q (lo-3) (by omega),show lo-3-1=lo-4 by omega]
  have ht := left_front_triple_transition q L lo hi ha (by omega) (by omega) hspan hr
  have hf := left_front_fourth_transition q L lo hi ha hlo hhi (by omega) hr
  dsimp only [FrontFourCycle.frontFourStep]
  rw [←hv]
  exact Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.1) ht)
    (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.1) ht)
      (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.2) ht) hf))

theorem right_front_four_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1),
      nextColumns q L ((gapStep q L (lo,hi)).2+2),
      nextColumns q L ((gapStep q L (lo,hi)).2+3)) =
      FrontFourCycle.frontFourStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (q (hi+3)) (carry q (L-hi-4)) := by
  have hv : carry q (L-hi-3)=(q (hi+3)+carry q (L-hi-4))/10 := by
    have hh := right_entry_carry q L (hi+3) ha hhi
    simpa only [show L-(hi+3)=L-hi-3 by omega,
      show L-hi-3-1=L-hi-4 by omega] using hh
  have ht := right_front_triple_transition q L lo hi ha (by omega) (by omega) hspan hr
  have hf := right_front_fourth_transition q L lo hi ha hlo hhi (by omega) hr
  dsimp only [FrontFourCycle.frontFourStep]
  rw [←hv]
  exact Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.1) ht)
    (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.1) ht)
      (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.2) ht) hf))

/-- Combine the accepted outer-two map with the left four-column map.
Both discarded inputs and the shared clock are actual source carries. -/
theorem outer_two_left_front_four_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    (outerTwoNext (q 0) (q 1) (carry q (L-2)),
      FrontFourCycle.frontFourStep (outerTwoCarry (q 0) (q 1) (carry q (L-2)))
        (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4)) (carry q (lo-4))) =
    ((nextColumns q L 0,nextColumns q L 1),
      (nextColumns q L ((gapStep q L (lo,hi)).1-1),
        nextColumns q L ((gapStep q L (lo,hi)).1-2),
        nextColumns q L ((gapStep q L (lo,hi)).1-3),
        nextColumns q L ((gapStep q L (lo,hi)).1-4))) := by
  obtain ⟨ho,hg⟩ := outer_two_actual_transition q L ha (by omega)
  rw [ho,hg,left_front_four_transition q L lo hi ha hlo hhi hspan hr]

theorem outer_two_right_front_four_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    (outerTwoNext (q 0) (q 1) (carry q (L-2)),
      FrontFourCycle.frontFourStep (outerTwoCarry (q 0) (q 1) (carry q (L-2)))
        (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3)) (carry q (L-hi-4))) =
    ((nextColumns q L 0,nextColumns q L 1),
      (nextColumns q L (gapStep q L (lo,hi)).2,
        nextColumns q L ((gapStep q L (lo,hi)).2+1),
        nextColumns q L ((gapStep q L (lo,hi)).2+2),
        nextColumns q L ((gapStep q L (lo,hi)).2+3))) := by
  obtain ⟨ho,hg⟩ := outer_two_actual_transition q L ha (by omega)
  rw [ho,hg,right_front_four_transition q L lo hi ha hlo hhi hspan hr]

#print axioms left_front_four_entry
#print axioms right_front_four_entry
#print axioms left_front_fourth_transition
#print axioms right_front_fourth_transition
#print axioms left_front_four_transition
#print axioms right_front_four_transition
#print axioms outer_two_left_front_four_transition
#print axioms outer_two_right_front_four_transition
end X07AdaptiveZeros

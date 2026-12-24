import P196.X07AdaptiveZeros.FrontPairSingleton
import P196.X07AdaptiveZeros.FrontTripleModel

/-! Positive-span, zero-entry extensions of the actual triple map.
These identities include a surviving singleton. The first two outputs
reuse FrontPairSingleton; no nonzero-entry singleton emission is used. -/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

theorem left_front_triple_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2),
      nextColumns q L ((gapStep q L (lo,hi)).1-3)) =
      frontTripleStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (carry q (lo-3)) := by
  have he : carry q (lo-2)=(q (lo-3)+carry q (lo-3))/10 := by
    rw [carry_pred q (lo-2) (by omega),show lo-2-1=lo-3 by omega]
  have hc : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have hb := carry_pred q lo (by omega)
  have hmirror : carry q (L-lo)=0 := by
    have hh := right_entry_carry q L lo ha (by omega)
    have hbit := carry_bounded q L ha.2.2.1 (L-lo-1) (by omega)
    rw [hr lo (Nat.le_refl _) hpos] at hh
    omega
  have hsym : q (L-lo)=q (lo-1) := by
    have hh := ha.2.2.2.1 (lo-1) (by omega)
    rw [show L-1-(lo-1)=L-lo by omega] at hh
    exact hh.symm
  have hsymFar : q (L-lo+1)=q (lo-2) := by
    have hh := ha.2.2.2.1 (lo-2) (by omega)
    rw [show L-1-(lo-2)=L-lo+1 by omega] at hh
    exact hh.symm
  have hafter : carry q (L-lo+1)=q (lo-1)/10 := by
    simp only [carry,hmirror,hsym,Nat.add_zero]
  have hafterTwo : carry q (L-lo+2)=(q (lo-2)+q (lo-1)/10)/10 := by
    rw [carry_pred q (L-lo+2) (by omega),
      show L-lo+2-1=L-lo+1 by omega,hsymFar,hafter]
  have hp :
      (nextColumns q L ((gapStep q L (lo,hi)).1-1),
        nextColumns q L ((gapStep q L (lo,hi)).1-2)) =
      ((frontTripleStep (carry q L) (q (lo-1)) (q (lo-2))
          (q (lo-3)) (carry q (lo-3))).1,
        (frontTripleStep (carry q L) (q (lo-1)) (q (lo-2))
          (q (lo-3)) (carry q (lo-3))).2.1) := by
    rw [front_triple_projection,←he]
    exact left_front_pair_zero_entry q L lo hi ha (by omega) (by omega) hpos hr hg ha0
  apply Prod.ext
  · exact congrArg (fun z : Nat × Nat => z.1) hp
  · apply Prod.ext
    · exact congrArg (fun z : Nat × Nat => z.2) hp
    · change nextColumns q L ((gapStep q L (lo,hi)).1-3)=
        frontThirdStep (carry q L) (q (lo-1)) (q (lo-2))
          (q (lo-3)) (carry q (lo-3))
      have hidx : (gapStep q L (lo,hi)).1=lo := by simp [gapStep,hg,ha0]
      rw [hidx]
      have hn := next_no_overflow q L (lo-3) ha hg (by omega)
      rw [show L-1-(lo-3)=L-lo+2 by omega,hafterTwo] at hn
      simpa [frontThirdStep,←he,←hc,←hb,hg,ha0] using hn

theorem right_front_triple_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (hb0 : carry q (L-hi)=0) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1),
      nextColumns q L ((gapStep q L (lo,hi)).2+2)) =
      frontTripleStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (carry q (L-hi-3)) := by
  have he : carry q (L-hi-2)=(q (hi+2)+carry q (L-hi-3))/10 := by
    have hh := right_entry_carry q L (hi+2) ha hhi
    simpa only [show L-(hi+2)=L-hi-2 by omega,
      show L-hi-2-1=L-hi-3 by omega] using hh
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have hh := right_entry_carry q L (hi+1) ha (by omega)
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using hh
  have hb := right_entry_carry q L hi ha (by omega)
  have hzero : carry q hi=0 := by
    have hh := carry_after_constant q L 0 (hi-1) ha (Or.inl rfl) (by omega)
      (hr (hi-1) (by omega) (by omega))
    simpa only [show hi-1+1=hi by omega,reset_zero] using hh
  have hafter : carry q (hi+1)=q hi/10 := by
    simp only [carry,hzero,Nat.add_zero]
  have hafterTwo : carry q (hi+2)=(q (hi+1)+q hi/10)/10 := by
    rw [carry_pred q (hi+2) (by omega),show hi+2-1=hi+1 by omega,hafter]
  have hp :
      (nextColumns q L (gapStep q L (lo,hi)).2,
        nextColumns q L ((gapStep q L (lo,hi)).2+1)) =
      ((frontTripleStep (carry q L) (q hi) (q (hi+1))
          (q (hi+2)) (carry q (L-hi-3))).1,
        (frontTripleStep (carry q L) (q hi) (q (hi+1))
          (q (hi+2)) (carry q (L-hi-3))).2.1) := by
    rw [front_triple_projection,←he]
    exact right_front_pair_zero_entry q L lo hi ha (by omega) (by omega) hpos hr hg hb0
  apply Prod.ext
  · exact congrArg (fun z : Nat × Nat => z.1) hp
  · apply Prod.ext
    · exact congrArg (fun z : Nat × Nat => z.2) hp
    · change nextColumns q L ((gapStep q L (lo,hi)).2+2)=
        frontThirdStep (carry q L) (q hi) (q (hi+1))
          (q (hi+2)) (carry q (L-hi-3))
      have hidx : (gapStep q L (lo,hi)).2=hi := by simp [gapStep,hg,hb0]
      rw [hidx]
      have hn := next_no_overflow q L (hi+2) ha hg hhi
      rw [hafterTwo,show L-1-(hi+2)=L-hi-3 by omega] at hn
      have hn' : nextColumns q L (hi+2)=
          (q (hi+2)+carry q (L-hi-3))%10+
            (q (hi+2)+(q (hi+1)+q hi/10)/10)%10 := by omega
      simpa [frontThirdStep,←he,←hc,←hb,hg,hb0] using hn'

#print axioms left_front_triple_zero_entry
#print axioms right_front_triple_zero_entry
end X07AdaptiveZeros

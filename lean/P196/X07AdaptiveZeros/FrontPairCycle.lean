import P196.X07AdaptiveZeros.FrontPairModel
import P196.X07AdaptiveZeros.JointWidthCycle

/-! The retained16-edge erosion/overflow saturation cycle has no lift
through the proposed two-coefficient front map. A local obstruction
already occurs at phases4,5,6, before any periodic closure is imposed.
No exclusion of other cycles or improved global rate is inferred here. -/
namespace X07AdaptiveZeros.FrontPairCycle

theorem erasing_pair (f e : Nat) (hc : (f+e)/10=1) :
    frontPairStep 0 9 f e=(1,9) := by
  simp [frontPairStep,hc]

theorem reset_then_zero_pair (e : Nat) (hc : (9+e)/10=0) :
    frontPairStep 0 1 9 e=(2,18) := by
  have he : e=0 := by omega
  subst e
  rfl

/-- Two zero near-carries cannot follow the erasure9->1 along nongrowth
edges. The second retained coefficient forces the next incoming carry. -/
theorem no_erasure_zero_zero (f0 f1 f2 e0 e1 e2 : Nat)
    (hc0 : (f0+e0)/10=1)
    (hs0 : frontPairStep 0 9 f0 e0=(1,f1))
    (hc1 : (f1+e1)/10=0)
    (hs1 : frontPairStep 0 1 f1 e1=(2,f2))
    (hc2 : (f2+e2)/10=0) : False := by
  have hf1 : f1=9 :=
    (congrArg Prod.snd ((erasing_pair f0 e0 hc0).symm.trans hs0)).symm
  subst f1
  have hf2 : f2=18 :=
    (congrArg Prod.snd ((reset_then_zero_pair e1 hc1).symm.trans hs1)).symm
  subst f2
  omega

private theorem near_itinerary_certificate :
    ∀ (f : Fin 19) (e0 e1 e2 : Fin 2),
      let s1 := frontPairStep 0 9 f.val e0.val
      let s2 := frontPairStep 0 s1.1 s1.2 e1.val
      let s3 := frontPairStep 0 s2.1 s2.2 e2.val
      ¬(s1.1=1 ∧ s2.1=2 ∧ s3.1=4) := by decide

/-- This stronger exclusion uses only the near states, without supplying
the old independently chosen near-control bits. -/
theorem no_near_nine_one_two_four (f e0 e1 e2 : Nat)
    (hf : f≤18) (he0 : e0≤1) (he1 : e1≤1) (he2 : e2≤1) :
    let s1 := frontPairStep 0 9 f e0
    let s2 := frontPairStep 0 s1.1 s1.2 e1
    let s3 := frontPairStep 0 s2.1 s2.2 e2
    ¬(s1.1=1 ∧ s2.1=2 ∧ s3.1=4) :=
  near_itinerary_certificate ⟨f,by omega⟩ ⟨e0,by omega⟩
    ⟨e1,by omega⟩ ⟨e2,by omega⟩

/-- Even a nonperiodic farther trace cannot follow all16 near states of
the established width-saturation cycle. Either one front already fails. -/
theorem no_width_saturation_lift (far extra : Nat → Nat)
    (hbound : ∀ i, i<16 → far i≤18 ∧ extra i≤1)
    (hstep : ∀ i, i<16 →
      frontPairStep (JointWidthCycle.growthAt i)
        (JointWidthCycle.stateAt i).left (far i) (extra i)=
          ((JointWidthCycle.stateAt (i+1)).left,far (i+1))) : False := by
  have h4 := hstep 4 (by decide)
  have h5 := hstep 5 (by decide)
  have h6 := hstep 6 (by decide)
  change frontPairStep 0 9 (far 4) (extra 4)=(1,far 5) at h4
  change frontPairStep 0 1 (far 5) (extra 5)=(2,far 6) at h5
  change frontPairStep 0 2 (far 6) (extra 6)=(4,far 7) at h6
  have hbad := no_near_nine_one_two_four (far 4) (extra 4) (extra 5) (extra 6)
    (hbound 4 (by decide)).1 (hbound 4 (by decide)).2
    (hbound 5 (by decide)).2 (hbound 6 (by decide)).2
  dsimp only at hbad
  rw [h4,h5,h6] at hbad
  exact hbad ⟨rfl,rfl,rfl⟩

#print axioms erasing_pair
#print axioms reset_then_zero_pair
#print axioms no_erasure_zero_zero
#print axioms no_near_nine_one_two_four
#print axioms no_width_saturation_lift
end X07AdaptiveZeros.FrontPairCycle

import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
import P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded

/-! Eliminate both q9 one-one correlations, covering actual row14
coefficients12 and16. The short actual carry chain ends in incompatible
row21 bounds. It uses existing shifted observations and no M16-specific
successor chain. Preserve the full original profiles and remaining
M14/M15 correlations. The whole M16 branch needs only original35/+12;
combining the old physical one-zero boundary excludes M12 under35/+13. -/
namespace UniformSixRelaxationProbe.Query22C0OneOneNineExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem two_positive_short_ports (x e y f : Nat)
    (upper : x≤12) (bite : e≤1) (bitf : f≤1)
    (first : 1=(x+e)/10) (step : y=(x+e)%10+x%10)
    (second : 1=(y+f)/10) :
    x=9 ∧ e=1 ∧ y=9 ∧ f=1 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have eone : e=1 := by omega
    have ynine : y=9 := by simpa only [nine,eone] using step
    exact ⟨nine,eone,ynine,by omega⟩
  · have large : 10≤x := by omega
    have remx : x%10+10=x := by omega
    have remsum : (x+e)%10+10=x+e := by omega
    have small : y≤5 := by omega
    omega

/-- Thin reuse of the accepted shifted12 Sixth/Seventh suppliers.
Only their existing actual row19 coefficients are projected. -/
private theorem observed_high197 {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    H 19 7=1 := by
  let a : Nat → Nat → Nat := fun i d => A (i+12) d
  let l : Nat → Nat → Nat := fun i d => L (i+12) d
  let h : Nat → Nat → Nat := fun i d => H (i+12) d
  have rules : Query22TwoLapTwentyFourRules.Rules a l h := r.base.shifted.base
  have vals : Query22TwoLapFiniteModel.Values a := values.2
  have lows : Query22TwoLapFiniteModel.Inlets l := inlets.2
  obtain ⟨_,cs,_,_⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h rules vals lows
  rcases cs with ⟨_,_,a19,_,_,_,_,_⟩
  have a196 : A 19 6=10 := a19
  have seventh := (Query22SeventhEighthProfile.seventh_eighth_profile a l h rules vals lows).1
  have a197 : A 19 7=9 := seventh.2.2.2.1
  have high196 : H 19 6=(A 19 6+H 19 5)/10 :=
    r.high 19 (by decide) 6 (by decide) (by decide)
  have bit195 := (r.bounds 19 (by decide) 5).2.2
  have h196 : H 19 6=1 := by rw [a196] at high196; omega
  have high197 : H 19 7=(A 19 7+H 19 6)/10 :=
    r.high 19 (by decide) 7 (by decide) (by decide)
  simpa only [a197,h196] using high197

/-- Both actual q9 correlations share this short same-array contradiction. -/
theorem one_one_nine_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (h197 : H 19 7=1)
    (later : LaterTailIntersection A L H) (full : ShiftedBoundarySeam A L H)
    (nine : A 17 9=9) (one : L 18 7=1) (second : L 18 8=1) : False := by
  have correlated := nine_tail_one_one_correlations later full one second
  have ports : A 17 9=9 ∧ H 17 9=0 ∧ A 18 9=9 ∧ A 19 8=5 ∧ L 17 9=1 := by
    rcases correlated with first | second | third | last
    · exact first.2
    · exact second.2
    · have other : A 17 9=14 := third.2.1
      omega
    · have other : A 17 9=15 := last.2.1
      omega
  have modes : OneOneModes A L := by
    rcases later.modes with branch | branch | branch | branch
    · have zero : L 18 7=0 := branch.1
      omega
    · have zero : L 18 7=0 := branch.1
      omega
    · have zero : L 18 8=0 := branch.2.1
      omega
    · exact branch.2.2
  have a1610 : A 16 10=2 ∨ A 16 10=11 := by
    have step13 := later.ports.step13
    rcases modes with first | second | third
    · rcases first with ⟨s,e,f,_d,_q⟩
      have m : A 14 11=12 := by omega
      have y : A 15 10=11 := by
        have step14 := later.ports.step14
        omega
      exact Or.inl (by simpa only [y,f] using later.ports.step15)
    · rcases second with ⟨s,e,f,_d,_q⟩
      have m : A 14 11=16 := by omega
      have y : A 15 10=15 := by
        have step14 := later.ports.step14
        omega
      exact Or.inr (by simpa only [y,f] using later.ports.step15)
    · rcases third with ⟨_s,_sum,_d,q⟩
      omega
  have h189 : H 18 9=1 := by
    rcases full.2.2 with branch | branch | branch
    · have zero : L 18 7=0 := branch.1
      omega
    · have zero : L 18 8=0 := branch.2.1
      omega
    · rcases branch.2.2 with ⟨_choice,_a,_b,_l,h⟩ |
        ⟨_a,_l,_b,_c,_h,h⟩ | ⟨_a,_l,_b,_c,_h,h,_d,_e⟩
      all_goals exact h
  have downstream : L 19 8=0 ∧ L 21 7=1 := by
    rcases full.2.1 with five | seven | eight
    · exact ⟨five.2.1,five.2.2.2.1⟩
    · have other : A 19 8=7 := seven.1
      have actual : A 19 8=5 := ports.2.2.2.1
      omega
    · have other : A 19 8=8 := eight.1
      have actual : A 19 8=5 := ports.2.2.2.1
      omega
  have low188 : L 18 8=(A 18 9+L 18 9)/10 :=
    r.low 18 (by decide) 8 (by decide) (by decide)
  have bit189 := (r.bounds 18 (by decide) 9).2.1
  have l189 : L 18 9=1 := by
    rw [second,ports.2.2.1] at low188
    omega
  have bit1610 := (r.bounds 16 (by decide) 10).2.1
  have even1610 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have first_bound : (A 16 10+L 16 10)%10≤3 := by
    rcases a1610 with two | eleven
    · rw [two]
      omega
    · rw [eleven]
      omega
  have other_bound : (A 16 11+H 16 10)%10<10 := Nat.mod_lt _ (by decide)
  have upper1710 : A 17 10≤12 := by omega
  have low179 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have odd1710 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have low189 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have picked := two_positive_short_ports
    (A 17 10) (L 17 10) (A 18 10) (L 18 10)
    upper1710 (r.bounds 17 (by decide) 10).2.1
    (r.bounds 18 (by decide) 10).2.1
    (by simpa only [ports.2.2.2.2] using low179)
    (by simpa only [ports.2.1,Nat.add_zero] using odd1710)
    (by simpa only [l189] using low189)
  have a1810 : A 18 10=9 := picked.2.2.1
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have a199 : A 19 9=0 := by
    simpa only [ports.2.2.1,l189,a1810,h189] using even189
  have high198 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have h198 : H 19 8=0 := by
    simpa only [ports.2.2.2.1,h197] using high198
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have a208 : A 20 8=11 := by
    simpa only [ports.2.2.2.1,downstream.1,h197] using odd198
  have odd199 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have bit199 := (r.bounds 19 (by decide) 9).2.1
  have small209 : A 20 9≤1 := by
    rw [a199,h198,Nat.zero_add] at odd199
    omega
  have low208 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have l208 : L 20 8=0 := by omega
  have high208 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have bit207 := (r.bounds 20 (by decide) 7).2.2
  have h208 : H 20 8=1 := by rw [a208] at high208; omega
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have upper218 : A 21 8≤3 := by
    rw [a208,l208,h208] at even208
    omega
  have low217 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have bit218 := (r.bounds 21 (by decide) 8).2.1
  rw [downstream.2] at low217
  omega

private theorem one_first_not_sixteen_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (h197 : H 19 7=1)
    (later : LaterTailIntersection A L H) (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) : A 14 11≠16 := by
  intro sixteen
  have bit : L 18 8≤1 := (r.bounds 18 (by decide) 8).2.1
  by_cases zero : L 18 8=0
  · have choices := nine_tail_one_zero_coefficient r later full one zero
    rcases choices with twelve | thirteen | seventeen <;> omega
  · have second : L 18 8=1 := by omega
    have correlated := nine_tail_one_one_correlations later full one second
    have nine : A 17 9=9 := by
      rcases correlated with first | second | third | last
      · exact first.2.1
      · exact second.2.1
      · have other : A 14 11=14 := third.1
        omega
      · have other : A 14 11=15 := last.1
        omega
    exact one_one_nine_excluded_core r h197 later full nine one second

private theorem one_one_surviving_correlations_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (h197 : H 19 7=1)
    (later : LaterTailIntersection A L H) (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (second : L 18 8=1) :
    CorrelatedTuple A L H 14 14 1 9 5 ∨ CorrelatedTuple A L H 15 15 1 11 7 := by
  have correlated := nine_tail_one_one_correlations later full one second
  rcases correlated with first | other | third | last
  · exact False.elim (one_one_nine_excluded_core r h197 later full first.2.1 one second)
  · exact False.elim (one_one_nine_excluded_core r h197 later full other.2.1 one second)
  · exact Or.inl third
  · exact Or.inr last

structure OneFirstRefinement (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedOneOneProfile A L H
  not_sixteen : L 18 7=1 → A 14 11≠16
  one_one : L 18 7=1 → L 18 8=1 →
    CorrelatedTuple A L H 14 14 1 9 5 ∨ CorrelatedTuple A L H 15 15 1 11 7

/-- Retain the complete observed and original one-one profiles.
The actual second bit stays free, and the one-one branch keeps both
surviving complete correlations without a realization assertion. -/
theorem observed_one_first_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      OneFirstRefinement A L H := by
  have old := observed_one_one_profile r extra values inlets
  have h197 := observed_high197 r values inlets
  refine ⟨old.1, { original := old.2, not_sixteen := ?_, one_one := ?_ }⟩
  · intro one
    rcases old.2.original.branches with nine | seven
    · exact one_first_not_sixteen_core r h197
        nine.original.later.intersection old.2.original.seam one
    · have zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
      exact False.elim (by omega)
  · intro one second
    rcases old.2.original.branches with nine | seven
    · exact one_one_surviving_correlations_core r h197
        nine.original.later.intersection old.2.original.seam one second
    · have zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
      exact False.elim (by omega)

theorem first228_one_first_refinement
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      OneFirstRefinement A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven ho
  exact observed_one_first_refinement r extra values inlets

/-- Reuse the unchanged physical one-zero M12 exclusion. The new one-one
correlation excludes M12 for the other bit; neither bit is a premise. -/
theorem first228_one_first_twelve_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    ¬(normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=12 ∧
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1) := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have profiles := first228_one_first_refinement Q hQ rotation t c hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega) values inlets
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    OneFirstRefinement A L H at profiles
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  intro selected
  change A 14 11=12 ∧ L 18 7=1 at selected
  have bit : L 18 8≤1 := (r.bounds 18 (by decide) 8).2.1
  by_cases zero : L 18 8=0
  · exact Query22C0TwelvePhysicalExcluded.first228_m12_excluded
      Q hQ rotation t c hc heven ho values inlets ⟨selected.1,selected.2,zero⟩
  · have second : L 18 8=1 := by omega
    have cases := profiles.2.one_one selected.2 second
    rcases cases with fourteen | fifteen
    · have other : A 14 11=14 := fourteen.1
      omega
    · have other : A 14 11=15 := fifteen.1
      omega

#print axioms UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.one_one_nine_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.observed_one_first_refinement
#print axioms UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.first228_one_first_refinement
#print axioms UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.first228_one_first_twelve_excluded
end UniformSixRelaxationProbe.Query22C0OneOneNineExcluded

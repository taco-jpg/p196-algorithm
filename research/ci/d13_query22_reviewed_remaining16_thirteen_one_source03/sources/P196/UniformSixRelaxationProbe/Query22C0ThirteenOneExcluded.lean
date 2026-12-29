import P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge
import Lean.Elab.Tactic.Omega.Frontend
import Lean.Elab.Tactic.ElabTerm

/-! The M13 one-carry arm is incompatible with its actual row22--29
return. The original complete profile is retained. No terminal-port
bound, complemented physical law, or later observation is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0ThirteenOneLateBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/- The arithmetic frontend follows Lean 4.19's checked Omega frontend
(Lean FRO, Apache-2.0). Only premise collection is narrowed: newly
introduced hypotheses are retained and the same proof generator and
auxiliary-theorem construction are used. No axiom is added. -/
open Lean Meta Elab Tactic in
elab "q22_omega_from" "[" hs:ident,* "]" : tactic => do
  let selected ← withMainContext do
    let ids ← getFVarIds (hs.getElems.map fun id => id.raw)
    pure (ids.toList.map mkFVar)
  let declName? ← Term.getDeclName?
  liftMetaFinishingTactic fun g => do
    let old ← g.withContext getLocalHyps
    let some g ← g.falseOrByContra | return ()
    g.withContext do
      let type ← g.getType
      let freshGoal ← mkFreshExprSyntheticOpaqueMVar type
      let introduced := (← getLocalHyps).toList.filter fun fact =>
        !old.contains fact
      Lean.Elab.Tactic.Omega.omega (selected ++ introduced) freshGoal.mvarId!
      let proof ← mkAuxTheorem (prefix? := declName?) type
        (← instantiateMVarsProfiling freshGoal) (zetaDelta := true)
      g.assign proof

private theorem one_return_sixth
    (x j y k h : Nat) (choices : (9≤x ∧ x≤12) ∨ x=18)
    (bitj : j≤1) (bitk : k≤1) (bith : h≤1)
    (low27 : 1=(x+j)/10)
    (odd27 : y=(x+j)%10+(x+1)%10)
    (low28 : k=(y+h)/10)
    (even28 : 7=(11+k)%10+(y+1)%10) :
    x=12 ∧ j=0 := by
  have _ := bitk
  rcases choices with small | eighteen
  · by_cases nine : x=9
    · have jone : j=1 := by q22_omega_from [low27, nine, bitj]
      have yzero : y=0 := by simpa only [nine,jone] using odd27
      have kzero : k=0 := by q22_omega_from [low28, yzero, bith]
      rw [yzero,kzero] at even28
      q22_omega_from [even28]
    · have large : 10≤x := by q22_omega_from [small, nine]
      have remLow : (x+j)%10+10=x+j := by q22_omega_from [low27]
      have remHigh : (x+1)%10+10=x+1 := by q22_omega_from [small, large]
      have form : y+19=2*x+j := by q22_omega_from [odd27, remLow, remHigh]
      have upper : y≤6 := by q22_omega_from [form, small, bitj]
      have kzero : k=0 := by q22_omega_from [low28, upper, bith]
      have remNext : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by q22_omega_from [upper])
      rw [kzero,remNext] at even28
      have yfive : y=5 := by q22_omega_from [even28]
      exact ⟨by q22_omega_from [form, yfive, bitj],by q22_omega_from [form, yfive, bitj]⟩
  · have form : y=17+j := by rw [eighteen] at odd27; q22_omega_from [odd27, bitj]
    have kone : k=1 := by q22_omega_from [low28, form, bitj, bith]
    have remNext : (y+1)%10=8+j := by q22_omega_from [form, bitj]
    rw [kone,remNext] at even28
    q22_omega_from [even28]

/-- The SAME M13 one-late profile forces incompatible row27 seventh
bounds. Every equation is an instance of the supplied actual-array Rules. -/
theorem thirteen_one_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : ThirteenOneLateProfile A L H) : False := by
  have l264 : L 26 4=1 := by
    rcases p.original.modes with zero | one
    · have z : L 17 9=0 := zero.1
      have o : L 17 9=1 := p.one_mode
      q22_omega_from [z, o]
    · exact one.2.2.2.2.2.2
  have right : L 28 4=1 := p.right_bit
  have a256 : A 25 6=9 := by
    have eqn := p.sixth.coefficient256
    q22_omega_from [eqn, right]
  have l256 : L 25 6=0 := by
    have eqn := p.sixth.inlet256
    q22_omega_from [eqn, l264]
  have a266 : A 26 6=18 := by
    have eqn := p.sixth.coefficient266
    q22_omega_from [eqn, right, l264]
  have h266 : H 26 6=1 := by
    simpa only [l264] using p.sixth.high266
  have a275 : A 27 5=15 := by
    simpa only [right] using p.third.left_fifth.2.2.2.1
  have l275 : L 27 5=1 := by
    simpa only [right] using p.third.left_fifth.2.2.2.2.1
  have a285 : A 28 5=11 := by
    simpa only [right] using p.third.left_fifth.2.2.2.2.2
  have a295 : A 29 5=7 := p.third.middle_fifth.1

  have bl228 := (r.bounds 22 (by decide) 8).2.1
  have bl238 := (r.bounds 23 (by decide) 8).2.1
  have bl247 := (r.bounds 24 (by decide) 7).2.1
  have bl248 := (r.bounds 24 (by decide) 8).2.1
  have bl257 := (r.bounds 25 (by decide) 7).2.1
  have bl258 := (r.bounds 25 (by decide) 8).2.1
  have bl266 := (r.bounds 26 (by decide) 6).2.1
  have bl267 := (r.bounds 26 (by decide) 7).2.1
  have bl276 := (r.bounds 27 (by decide) 6).2.1
  have bl285 := (r.bounds 28 (by decide) 5).2.1
  have bl286 := (r.bounds 28 (by decide) 6).2.1
  have bh236 := (r.bounds 23 (by decide) 6).2.2
  have bh246 := (r.bounds 24 (by decide) 6).2.2
  have bh274 := (r.bounds 27 (by decide) 4).2.2
  have bh284 := (r.bounds 28 (by decide) 4).2.2

  have even228 : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
    r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  have rem228 : (18+L 22 8)%10=8+L 22 8 := by q22_omega_from [bl228]
  have lower238 : 8≤A 23 8 := by
    rw [p.coefficient228,rem228] at even228
    q22_omega_from [even228]
  have low237 : L 23 7=(A 23 8+L 23 8)/10 :=
    r.low 23 (by decide) 7 (by decide) (by decide)
  have small238 : A 23 8+L 23 8≤9 := by
    rw [p.inlet237] at low237
    q22_omega_from [low237]
  have high237 : H 23 7=(A 23 7+H 23 6)/10 :=
    r.high 23 (by decide) 7 (by decide) (by decide)
  have h237 : H 23 7=1 := by rw [p.coefficient237] at high237; q22_omega_from [high237, bh236]
  have odd238 : A 24 8=(A 23 8+L 23 8)%10+(A 23 8+H 23 7)%10 :=
    r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
  have choices238 :
      (A 23 8=8 ∧ L 23 8=0) ∨
      (A 23 8=8 ∧ L 23 8=1) ∨
      (A 23 8=9 ∧ L 23 8=0) := by q22_omega_from [lower238, small238]
  have choices248 : A 24 8=9 ∨ A 24 8=17 ∨ A 24 8=18 := by
    rcases choices238 with h | h | h
    · right; left
      simpa only [h.1,h.2,h237] using odd238
    · right; right
      simpa only [h.1,h.2,h237] using odd238
    · left
      simpa only [h.1,h.2,h237] using odd238

  have high247 : H 24 7=(A 24 7+H 24 6)/10 :=
    r.high 24 (by decide) 7 (by decide) (by decide)
  have h247 : H 24 7=1 := by rw [p.coefficient247] at high247; q22_omega_from [high247, bh246]
  have low247 : L 24 7=(A 24 8+L 24 8)/10 :=
    r.low 24 (by decide) 7 (by decide) (by decide)
  have even247 : A 25 7=(A 24 7+L 24 7)%10+(A 24 8+H 24 7)%10 :=
    r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
  have rem247 : (10+L 24 7)%10=L 24 7 := by q22_omega_from [bl247]
  rw [p.coefficient247,h247,rem247] at even247
  have low256 : L 25 6=(A 25 7+L 25 7)/10 :=
    r.low 25 (by decide) 6 (by decide) (by decide)
  have small257 : A 25 7+L 25 7≤9 := by rw [l256] at low256; q22_omega_from [low256]
  have choices257 : A 25 7≤1 ∨ A 25 7=9 := by
    rcases choices248 with nine | seventeen | eighteen
    · left
      rw [nine] at even247
      q22_omega_from [even247, bl247]
    · right
      have l247 : L 24 7=1 := by rw [seventeen] at low247; q22_omega_from [low247, bl248]
      rw [seventeen,l247] at even247
      q22_omega_from [even247]
    · have l247 : L 24 7=1 := by rw [eighteen] at low247; q22_omega_from [low247, bl248]
      rw [eighteen,l247] at even247
      q22_omega_from [even247, small257]
  have high256 : H 25 6=(A 25 6+H 25 5)/10 :=
    r.high 25 (by decide) 6 (by decide) (by decide)
  have h256 : H 25 6=0 := by
    simpa only [a256,p.sixth.high255] using high256
  have odd257 : A 26 7=(A 25 7+L 25 7)%10+(A 25 7+H 25 6)%10 :=
    r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
  have rem257l : (A 25 7+L 25 7)%10=A 25 7+L 25 7 :=
    Nat.mod_eq_of_lt (by q22_omega_from [small257])
  have rem257 : A 25 7%10=A 25 7 := Nat.mod_eq_of_lt (by q22_omega_from [small257])
  have form267 : A 26 7=2*A 25 7+L 25 7 := by
    rw [h256,Nat.add_zero,rem257l,rem257] at odd257
    q22_omega_from [odd257]
  have choices267 : A 26 7≤3 ∨ A 26 7=18 := by
    rcases choices257 with small | nine
    · left; q22_omega_from [form267, small, bl257]
    · right; q22_omega_from [form267, nine, small257]
  have low266 : L 26 6=(A 26 7+L 26 7)/10 :=
    r.low 26 (by decide) 6 (by decide) (by decide)
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  rw [a266,h266] at even266
  have choices276 : (9≤A 27 6 ∧ A 27 6≤12) ∨ A 27 6=18 := by
    rcases choices267 with small | eighteen
    · have l266 : L 26 6=0 := by q22_omega_from [low266, small, bl267]
      have rem : (A 26 7+1)%10=A 26 7+1 := Nat.mod_eq_of_lt (by q22_omega_from [small])
      rw [l266,rem] at even266
      left
      constructor <;> q22_omega_from [even266, small]
    · have l266 : L 26 6=1 := by q22_omega_from [low266, eighteen, bl267]
      rw [eighteen,l266] at even266
      right
      q22_omega_from [even266]

  have low275 : L 27 5=(A 27 6+L 27 6)/10 :=
    r.low 27 (by decide) 5 (by decide) (by decide)
  have high275 : H 27 5=(A 27 5+H 27 4)/10 :=
    r.high 27 (by decide) 5 (by decide) (by decide)
  have h275 : H 27 5=1 := by rw [a275] at high275; q22_omega_from [high275, bh274]
  have odd276 : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
    r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
  have low285 : L 28 5=(A 28 6+L 28 6)/10 :=
    r.low 28 (by decide) 5 (by decide) (by decide)
  have high285 : H 28 5=(A 28 5+H 28 4)/10 :=
    r.high 28 (by decide) 5 (by decide) (by decide)
  have h285 : H 28 5=1 := by rw [a285] at high285; q22_omega_from [high285, bh284]
  have even285 : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
    r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
  have returned := one_return_sixth
    (A 27 6) (L 27 6) (A 28 6) (L 28 5) (L 28 6)
    choices276 bl276 bl285 bl286
    (by simpa only [l275] using low275)
    (by simpa only [h275] using odd276) low285
    (by simpa only [a295,a285,h285] using even285)
  have a276 : A 27 6=12 := returned.1
  have l276 : L 27 6=0 := returned.2
  have a267 : A 26 7=3 := by
    rcases choices267 with small | eighteen
    · have l266 : L 26 6=0 := by q22_omega_from [low266, small, bl267]
      have rem : (A 26 7+1)%10=A 26 7+1 := Nat.mod_eq_of_lt (by q22_omega_from [small])
      rw [l266,rem] at even266
      q22_omega_from [even266, a276]
    · have l266 : L 26 6=1 := by q22_omega_from [low266, eighteen, bl267]
      rw [eighteen,l266] at even266
      q22_omega_from [even266, a276]
  have a257 : A 25 7=1 := by q22_omega_from [form267, a267, bl257]
  have l257 : L 25 7=1 := by q22_omega_from [form267, a267, a257]
  have a248 : A 24 8=9 := by
    rcases choices248 with nine | seventeen | eighteen
    · exact nine
    · rw [seventeen] at even247
      q22_omega_from [even247, a257]
    · rw [eighteen] at even247
      q22_omega_from [even247, a257]
  have l247 : L 24 7=1 := by rw [a248] at even247; q22_omega_from [even247, a257]
  have l248 : L 24 8=1 := by rw [a248,l247] at low247; q22_omega_from [low247, bl248]

  have high248 : H 24 8=(A 24 8+H 24 7)/10 :=
    r.high 24 (by decide) 8 (by decide) (by decide)
  have h248 : H 24 8=1 := by simpa only [a248,h247] using high248
  have even248 : A 25 8=(A 24 8+L 24 8)%10+(A 24 9+H 24 8)%10 :=
    r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
  have upper258 : A 25 8≤9 := by
    rw [a248,l248,h248] at even248
    have rem : (A 24 9+1)%10<10 := Nat.mod_lt _ (by decide)
    q22_omega_from [even248, rem]
  have low257 : L 25 7=(A 25 8+L 25 8)/10 :=
    r.low 25 (by decide) 7 (by decide) (by decide)
  have a258 : A 25 8=9 := by rw [l257] at low257; q22_omega_from [low257, upper258, bl258]
  have l258 : L 25 8=1 := by q22_omega_from [low257, l257, a258, bl258]
  have high257 : H 25 7=(A 25 7+H 25 6)/10 :=
    r.high 25 (by decide) 7 (by decide) (by decide)
  have h257 : H 25 7=0 := by simpa only [a257,h256] using high257
  have odd258 : A 26 8=(A 25 8+L 25 8)%10+(A 25 8+H 25 7)%10 :=
    r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
  have a268 : A 26 8=9 := by simpa only [a258,l258,h257] using odd258
  have high267 : H 26 7=(A 26 7+H 26 6)/10 :=
    r.high 26 (by decide) 7 (by decide) (by decide)
  have h267 : H 26 7=0 := by simpa only [a267,h266] using high267
  have even267 : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
    r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have rem267 : (3+L 26 7)%10=3+L 26 7 := Nat.mod_eq_of_lt (by q22_omega_from [bl267])
  have lower277 : 12≤A 27 7 := by
    rw [a267,a268,h267,Nat.add_zero,rem267] at even267
    q22_omega_from [even267]
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  rw [l276] at low276
  q22_omega_from [low276, lower277]

structure RetainedThirteenZeroSelection (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedThirteenLateProfile A L H
  zero_forced : A 14 11=13 → L 18 7=1 → L 18 8=0 → L 17 9=0

/-- Preserve the complete physical caller and predecessor profiles while
selecting the remaining zero-carry arm of the actual M13 branch. -/
theorem first228_thirteen_zero_selection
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
      RetainedThirteenZeroSelection A L H := by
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
    (by intro u hu hv; have bound := ho u hu hv; q22_omega_from [bound])
  have old := first228_thirteen_late_profile
    Q hQ rotation t c hc heven ho values inlets
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedThirteenZeroSelection A L H
  refine ⟨old.1, { original := old.2, zero_forced := ?_ }⟩
  intro thirteen first second
  by_cases zero : L 17 9=0
  · exact zero
  · have bound := (r.bounds 17 (by decide) 9).2.1
    have one : L 17 9=1 := by q22_omega_from [bound, zero]
    exact False.elim (thirteen_one_excluded_core r
      (old.2.one_late thirteen first second one))

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded.thirteen_one_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded.first228_thirteen_zero_selection
end UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded

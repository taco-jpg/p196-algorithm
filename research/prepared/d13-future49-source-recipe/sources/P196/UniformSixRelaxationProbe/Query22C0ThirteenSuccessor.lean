import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection

/-! Necessary actual-array successors of M13 with first bit one and
second bit zero. The high row12 mode is forced; both later seam alternatives
remain correlated with their original actual carries. The observed profile
and complete retained profiles are preserved. No new observation, selected
model, periodicity, low11 or depth12 update law is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenSuccessor
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ThirteenSeamModes (A L : Nat → Nat → Nat) : Prop :=
  (L 17 9=0 ∧ A 18 9=2 ∧ A 19 8=7 ∧ L 19 8=1 ∧
    A 21 7=6 ∧ L 21 7=0 ∧ L 26 4=0) ∨
  (L 17 9=1 ∧ A 18 9=3 ∧ A 19 8=8 ∧ L 19 8=0 ∧
    A 21 7=7 ∧ L 21 7=0 ∧ L 26 4=1)

private theorem zero_mode_initial
    (v e z f k x u y g b q j : Nat)
    (lower : 3≤v) (small : v+e≤9) (bite : e≤1) (bitf : f≤1)
    (bitu : u≤1) (bitg : g≤1) (bitj : j≤1) (zbound : z≤18)
    (step15 : z=(v+e)%10+(v+1)%10)
    (low16 : k=(z+f)/10) (step16 : x=(4+k)%10+z%10)
    (low17 : 0=(x+u)/10)
    (step17 : y=(x+u)%10+(x+1)%10)
    (low18 : b=(y+g)/10) (step18 : q=(2+b)%10+y%10)
    (low19 : 1=(q+j)/10) : v=5 ∨ v=6 := by
  have kbit : k≤1 := by omega
  have first15 : (v+e)%10=v+e := Nat.mod_eq_of_lt (by omega)
  have first16 : (4+k)%10=4+k := Nat.mod_eq_of_lt (by omega)
  rw [first15] at step15
  rw [first16] at step16
  have xsmall : x+u≤9 := by omega
  have vsmall : v≤8 := by
    by_cases smallV : v≤8
    · exact smallV
    ·
      have vnine : v=9 := by omega
      have ezero : e=0 := by omega
      have znine : z=9 := by simpa only [vnine,ezero] using step15
      rw [znine] at step16
      omega
  have second15 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  rw [second15] at step15
  have zlarge : 10≤z := by
    by_cases largeZ : 10≤z
    · exact largeZ
    ·
      have rem : z%10=z := Nat.mod_eq_of_lt (by omega)
      rw [rem] at step16
      omega
  have kone : k=1 := by omega
  have remz : z%10+10=z := by omega
  have form : x+5=z := by omega
  have lowerx : 7≤x := by
    by_cases largeX : 7≤x
    · exact largeX
    ·
      have upperx : x≤6 := by omega
      have first17 : (x+u)%10=x+u := Nat.mod_eq_of_lt (by omega)
      have second17 : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      rw [first17,second17] at step17
      have ylower : 11≤y := by omega
      have yupper : y≤14 := by omega
      have bone : b=1 := by omega
      have remy : y%10+10=y := by omega
      rw [bone] at step18
      omega
  omega

structure ThirteenAnchors (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailSeamAttachment A L H
  seam : ShiftedBoundarySeam A L H
  selected : A 14 11=13
  first_bit : L 18 7=1
  second_bit : L 18 8=0
  mode12 : L 12 10=1
  coefficient1211 : A 12 11=16
  inlet1211 : L 12 11=0
  high1211 : H 12 11=1
  coefficient1212 : A 12 12=9
  coefficient1311 : A 13 11=6
  inlet1311 : L 13 11=1
  coefficient1510 : A 15 10=12
  inlet1510 : L 15 10=0
  coefficient1610 : A 16 10=4
  inlet169 : L 16 9=0
  coefficient179 : A 17 9=11
  high179 : H 17 9=1
  high189 : H 18 9=0
  high1411 : H 14 11=1
  high1510 : H 15 10=1
  high1610 : H 16 10=0
  lower1511 : 3≤A 15 11
  small1511 : A 15 11+L 15 11≤9
  modes : ThirteenSeamModes A L
  zero_initial : L 17 9=0 → A 15 11=5 ∨ A 15 11=6

/-- Force the high layer and retain both actual downstream seam modes. -/
theorem thirteen_anchors_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : NineTailSeamAttachment A L H) (full : ShiftedBoundarySeam A L H)
    (thirteen : A 14 11=13) (first : L 18 7=1) (second : L 18 8=0) :
    ThirteenAnchors A L H := by
  have ports := original.original.later.intersection.ports
  have bit13 : L 13 11≤1 := (r.bounds 13 (by decide) 11).2.1
  have balance := ports.step13
  rw [thirteen] at balance
  have coefficient1311 : A 13 11=6 := by omega
  have inlet1311 : L 13 11=1 := by omega
  have high_layer : Query22C0KOneNinthIntersection.KOneProfile A L H := by
    rcases original.original.later.layers with low | high
    · have lower := low.lower13
      rw [first,coefficient1311] at lower
      omega
    · exact high
  have coefficient1211 : A 12 11=16 := by
    simpa only [first] using high_layer.eleventh12
  have row12 := high_layer.row12
  rw [first,coefficient1311] at row12
  have inlet1211 : L 12 11=0 := by omega
  have bound1212 : A 12 12≤18 := (r.bounds 12 (by decide) 12).1
  have coefficient1212 : A 12 12=9 := by omega
  have coefficient1510 : A 15 10=12 := by
    have step := ports.step14
    rw [thirteen,first] at step
    omega
  have bit15 : L 15 10≤1 := (r.bounds 15 (by decide) 10).2.1
  have coefficient1610_form : A 16 10=4+L 15 10 := by
    have step := ports.step15
    rw [coefficient1510] at step
    have rem : (12+L 15 10)%10=2+L 15 10 := by omega
    rw [rem] at step
    omega
  have inlet169 : L 16 9=0 := by
    have bit : L 16 10≤1 := (r.bounds 16 (by decide) 10).2.1
    have law := ports.low169
    omega
  have row4 : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 :=
    full.1.1.2.2.1
  have coefficient179_form : A 17 9=11+L 15 10 := by
    have rem : (A 16 10+1)%10=A 16 10+1 := Nat.mod_eq_of_lt (by omega)
    rw [first,inlet169,rem] at row4
    omega
  have actual : ShiftedOneZeroCases A L ∧ H 17 9=1 ∧ H 18 9=0 := by
    rcases full.2.2 with zero | middle | one
    · have contrary : L 18 7=0 := zero.1
      omega
    · exact middle.2.2
    · have contrary : L 18 8=1 := one.2.1
      omega
  have choice : A 17 9=10 ∨ A 17 9=11 := by
    rcases actual.1 with ten | eleven | eleven
    · exact Or.inl ten.1
    · exact Or.inr eleven.1
    · exact Or.inr eleven.1
  have inlet1510 : L 15 10=0 := by
    rcases choice with ten | eleven <;> omega
  have coefficient1610 : A 16 10=4 := by omega
  have coefficient179 : A 17 9=11 := by omega
  have narrow : (L 17 9=0 ∧ A 18 9=2 ∧ A 19 8=7) ∨
      (L 17 9=1 ∧ A 18 9=3 ∧ A 19 8=8) := by
    rcases actual.1 with ten | zero | one
    · have contrary : A 17 9=10 := ten.1
      omega
    · exact Or.inl zero.2
    · exact Or.inr one.2
  have modes : ThirteenSeamModes A L := by
    rcases narrow with zero | one
    · have seven : A 19 8=7 := zero.2.2
      have tail : L 19 8=1 ∧ A 21 7=6 ∧ L 21 7=0 ∧ L 26 4=0 := by
        rcases full.2.1 with five | good | eight
        · have contrary : A 19 8=5 := five.1
          omega
        · exact good.2
        · have contrary : A 19 8=8 := eight.1
          omega
      exact Or.inl ⟨zero.1,zero.2.1,seven,tail⟩
    · have eight : A 19 8=8 := one.2.2
      have tail : L 19 8=0 ∧ A 21 7=7 ∧ L 21 7=0 ∧ L 26 4=1 := by
        rcases full.2.1 with five | seven | good
        · have contrary : A 19 8=5 := five.1
          omega
        · have contrary : A 19 8=7 := seven.1
          omega
        · exact good.2
      exact Or.inr ⟨one.1,one.2.1,eight,tail⟩
  have high14 : H 14 11=(A 14 11+H 14 10)/10 := extra.high11 14 (by decide)
  have high1411 : H 14 11=1 := by
    simpa only [thirteen,ports.high1410] using high14
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have high1510 : H 15 10=1 := by
    simpa only [coefficient1510,ports.high159] using high15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have high1610 : H 16 10=0 := by
    have bit : H 16 9≤1 := (r.bounds 16 (by decide) 9).2.2
    omega
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  have small1511 : A 15 11+L 15 11≤9 := by omega
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have bit14 : L 14 11≤1 := (r.bounds 14 (by decide) 11).2.1
  have rem : (13+L 14 11)%10=3+L 14 11 := by omega
  have lower1511 : 3≤A 15 11 := by
    rw [thirteen,high1411,rem] at even14
    omega
  have zero_initial : L 17 9=0 → A 15 11=5 ∨ A 15 11=6 := by
    intro zero
    have early : A 18 9=2 ∧ L 19 8=1 := by
      rcases modes with left | right
      · exact ⟨left.2.1,left.2.2.2.1⟩
      · have contrary : L 17 9=1 := right.1
        omega
    have step15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+1)%10 := by
      have law := extra.odd11 15 (by decide) (by decide)
      simpa only [high1510] using law
    have low16 : L 16 10=(A 16 11+L 16 11)/10 := extra.low10 16 (by decide)
    have step16 : A 17 10=(4+L 16 10)%10+(A 16 11)%10 := by
      have law := r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
      simpa only [coefficient1610,high1610,Nat.add_zero] using law
    have low17 : 0=(A 17 10+L 17 10)/10 := by
      simpa only [zero] using r.low 17 (by decide) 9 (by decide) (by decide)
    have step17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+1)%10 := by
      have law := r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
      simpa only [actual.2.1] using law
    have low18 : L 18 9=(A 18 10+L 18 10)/10 :=
      r.low 18 (by decide) 9 (by decide) (by decide)
    have step18 : A 19 9=(2+L 18 9)%10+(A 18 10)%10 := by
      have law := r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
      simpa only [early.1,actual.2.2,Nat.add_zero] using law
    have low19 : 1=(A 19 9+L 19 9)/10 := by
      simpa only [early.2] using r.low 19 (by decide) 8 (by decide) (by decide)
    exact zero_mode_initial (A 15 11) (L 15 11) (A 16 11) (L 16 11)
      (L 16 10) (A 17 10) (L 17 10) (A 18 10) (L 18 10)
      (L 18 9) (A 19 9) (L 19 9)
      lower1511 small1511 (r.bounds 15 (by decide) 11).2.1
      (r.bounds 16 (by decide) 11).2.1 (r.bounds 17 (by decide) 10).2.1
      (r.bounds 18 (by decide) 10).2.1 (r.bounds 19 (by decide) 9).2.1
      (r.bounds 16 (by decide) 11).1 step15 low16 step16 low17 step17 low18 step18 low19
  exact {
    original := original, seam := full, selected := thirteen
    first_bit := first, second_bit := second
    mode12 := high_layer.inlet12
    coefficient1211 := coefficient1211, inlet1211 := inlet1211
    high1211 := high_layer.high1211, coefficient1212 := coefficient1212
    coefficient1311 := coefficient1311, inlet1311 := inlet1311
    coefficient1510 := coefficient1510, inlet1510 := inlet1510
    coefficient1610 := coefficient1610, inlet169 := inlet169
    coefficient179 := coefficient179, high179 := actual.2.1, high189 := actual.2.2
    high1411 := high1411, high1510 := high1510, high1610 := high1610
    lower1511 := lower1511, small1511 := small1511, modes := modes
    zero_initial := zero_initial }

structure RetainedThirteenProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedOneOneProfile A L H
  thirteen : A 14 11=13 → L 18 7=1 → L 18 8=0 → ThirteenAnchors A L H

/-- Preserve all old profiles while attaching the actual M13 successors. -/
theorem observed_thirteen_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedThirteenProfile A L H := by
  have old := observed_one_one_profile r extra values inlets
  refine ⟨old.1, { original := old.2, thirteen := ?_ }⟩
  intro thirteen one zero
  rcases old.2.original.branches with nine | seven
  · exact thirteen_anchors_core r extra nine old.2.original.seam thirteen one zero
  · have contrary : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    exact False.elim (by omega)

theorem first228_thirteen_profile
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
      RetainedThirteenProfile A L H := by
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
  exact observed_thirteen_profile r extra values inlets

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.thirteen_anchors_core
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.observed_thirteen_profile
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.first228_thirteen_profile
end UniformSixRelaxationProbe.Query22C0ThirteenSuccessor

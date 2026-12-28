import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded

/-! Generic M14 transport of the frozen branch source.
The numerical declarations and core proof bodies are preserved exactly.
The complete generic parent remains attached; native verification is pending. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules
open Query22C0GenericFourteenTwelveReturnExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

abbrev ThirteenPredecessorCases (A L H : Nat → Nat → Nat) : Prop :=
  (L 26 7=0 ∧ A 25 9=17 ∧ H 25 9=1 ∧
    A 25 10=14 ∧ L 25 10=0 ∧ H 25 10=1) ∨
  (L 26 7=1 ∧ A 25 9=7 ∧ H 25 9=0 ∧
    A 25 10=9 ∧ L 25 10=1 ∧ H 25 10=0) ∨
  (L 26 7=1 ∧ A 25 9=7 ∧ H 25 9=0 ∧
    A 25 10=14 ∧ L 25 10=1 ∧ H 25 10=1)

structure ThirteenReturnPorts (A L H : Nat → Nat → Nat) : Prop where
  coefficient279 : A 27 9=6
  inlet279 : L 27 9=1
  high279 : H 27 9=0
  inlet268 : L 26 8=1
  coefficient269 : A 26 9=16
  inlet269 : L 26 9=0
  high269 : H 26 9=1
  coefficient2610 : A 26 10=9
  inlet2610 : L 26 10=0
  high2610 : H 26 10=1
  inlet259 : L 25 9=1
  coefficient289 : A 28 9=13
  high289 : H 28 9=1
  step2710 : A 27 10=9+(A 26 11+1)%10
  lower2710 : 9≤A 27 10
  positive2710 : 10≤A 27 10+L 27 10
  preimages : ThirteenPredecessorCases A L H

structure FourteenThirteenReturnProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenFourReturnProfile A L H
  thirteen_ports : A 29 8=13 → ThirteenReturnPorts A L H

theorem fourteen_thirteen_return_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenFourReturnProfile A L H) :
    FourteenThirteenReturnProfile A L H := by
  refine ⟨p,?_⟩
  intro selected
  have q := p.original
  have bg := (r.bounds 26 (by decide) 7).2.1
  have bk := (r.bounds 26 (by decide) 8).2.1
  have be := (r.bounds 26 (by decide) 9).2.1
  have bx := (r.bounds 26 (by decide) 10).1
  have bj := (r.bounds 26 (by decide) 10).2.1
  have bl279 := (r.bounds 27 (by decide) 9).2.1
  have b2510 := (r.bounds 25 (by decide) 10).1
  have bl2510 := (r.bounds 25 (by decide) 10).2.1
  have same := q.same298
  have doubled := q.step279
  have a289 : A 28 9=13 := by omega
  have a279 : A 27 9=6 := by omega
  have l279 : L 27 9=1 := by omega
  have even269 : A 27 9=(A 26 9+L 26 9)%10+(A 26 10+H 26 9)%10 :=
    r.even 26 (by decide) (by decide) 9 (by decide) (by decide)
  have reduced : 6=(7+9*L 26 8+L 26 9)%10+(A 26 10+L 26 8)%10 := by
    simpa only [a279,q.coefficient269,q.high269] using even269
  have k1 : L 26 8=1 := by
    by_cases zero : L 26 8=0
    · rw [zero] at reduced
      omega
    · omega
  have a269 : A 26 9=16 := by
    have eq := q.coefficient269
    rw [k1] at eq
    omega
  have h269 : H 26 9=1 := by
    have eq := q.high269
    omega
  have l269 : L 26 9=0 := by
    rw [k1] at reduced
    omega
  have a2610 : A 26 10=9 := by
    rw [k1,l269] at reduced
    omega
  have low269 : L 26 9=(A 26 10+L 26 10)/10 :=
    r.low 26 (by decide) 9 (by decide) (by decide)
  have l2610 : L 26 10=0 := by
    rw [l269,a2610] at low269
    omega
  have high2610 : H 26 10=(A 26 10+H 26 9)/10 :=
    r.high 26 (by decide) 10 (by decide) (by decide)
  have h2610 : H 26 10=1 := by
    rw [a2610,h269] at high2610
    omega
  have high279 : H 27 9=(A 27 9+H 27 8)/10 :=
    r.high 27 (by decide) 9 (by decide) (by decide)
  have h279 : H 27 9=0 := by
    rw [a279,q.original.high278] at high279
    omega
  have l259 : L 25 9=1 := by
    have eq := q.inlet259
    omega
  have previous : A 25 9+10*L 26 7=17 := by
    have eq := q.step259
    rw [k1] at eq
    omega
  have high259 : H 25 9=(A 25 9+H 25 8)/10 :=
    r.high 25 (by decide) 9 (by decide) (by decide)
  have low259 : L 25 9=(A 25 10+L 25 10)/10 :=
    r.low 25 (by decide) 9 (by decide) (by decide)
  have odd2510 : A 26 10=(A 25 10+L 25 10)%10+(A 25 10+H 25 9)%10 :=
    r.odd 25 (by decide) (by decide) 10 (by decide) (by decide)
  have high2510 : H 25 10=(A 25 10+H 25 9)/10 :=
    r.high 25 (by decide) 10 (by decide) (by decide)
  have positive25 : 1=(A 25 10+L 25 10)/10 := by
    simpa only [l259] using low259
  have step25 : 9=(A 25 10+L 25 10)%10+(A 25 10+H 25 9)%10 := by
    simpa only [a2610] using odd2510
  have preimages : ThirteenPredecessorCases A L H := by
    have bits : L 26 7=0 ∨ L 26 7=1 := by omega
    rcases bits with zero | one
    · have a259 : A 25 9=17 := by omega
      have h259 : H 25 9=1 := by
        rw [a259,q.high258] at high259
        omega
      have x : A 25 10=14 := by
        rw [h259] at step25
        omega
      have e : L 25 10=0 := by
        rw [h259,x] at step25
        omega
      have h : H 25 10=1 := by
        rw [x,h259] at high2510
        omega
      exact Or.inl ⟨zero,a259,h259,x,e,h⟩
    · have a259 : A 25 9=7 := by omega
      have h259 : H 25 9=0 := by
        rw [a259,q.high258] at high259
        omega
      have cases : A 25 10=9 ∨ A 25 10=14 := by
        rw [h259] at step25
        omega
      rcases cases with nine | fourteen
      · have e : L 25 10=1 := by omega
        have h : H 25 10=0 := by
          rw [nine,h259] at high2510
          omega
        exact Or.inr (Or.inl ⟨one,a259,h259,nine,e,h⟩)
      · have e : L 25 10=1 := by
          rw [h259,fourteen] at step25
          omega
        have h : H 25 10=1 := by
          rw [fourteen,h259] at high2510
          omega
        exact Or.inr (Or.inr ⟨one,a259,h259,fourteen,e,h⟩)
  have high289 : H 28 9=(A 28 9+H 28 8)/10 :=
    r.high 28 (by decide) 9 (by decide) (by decide)
  have h289 : H 28 9=1 := by
    rw [a289,q.high288] at high289
    omega
  have even2610 : A 27 10=(A 26 10+L 26 10)%10+(A 26 11+H 26 10)%10 :=
    r.even 26 (by decide) (by decide) 10 (by decide) (by decide)
  have nineZero : (9+0 : Nat)%10=9 := by decide
  have step2710 : A 27 10=9+(A 26 11+1)%10 := by
    simpa only [a2610,l2610,h2610,nineZero] using even2610
  have lower2710 : 9≤A 27 10 := by omega
  have low279 : L 27 9=(A 27 10+L 27 10)/10 :=
    r.low 27 (by decide) 9 (by decide) (by decide)
  have positive2710 : 10≤A 27 10+L 27 10 := by
    rw [l279] at low279
    omega
  exact ⟨a279,l279,h279,k1,a269,l269,h269,a2610,l2610,h2610,l259,
    a289,h289,step2710,lower2710,positive2710,preimages⟩

theorem first228_one_first_fourteen_thirteen_return
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fourteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=14) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      Query22C0OneOneSeamProjection.RetainedOneOneProfile A L H ∧
      FourteenThirteenReturnProfile A L H := by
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
  have profiles := first228_one_first_fourteen_four_return
    Q hQ rotation t c hc heven ho values inlets one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0OneOneSeamProjection.RetainedOneOneProfile A L H ∧
    FourteenThirteenReturnProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_thirteen_return_core r profiles.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn.fourteen_thirteen_return_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn.first228_one_first_fourteen_thirteen_return
end UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn

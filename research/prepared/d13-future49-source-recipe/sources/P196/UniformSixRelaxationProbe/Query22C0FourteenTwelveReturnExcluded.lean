import P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn
import P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary

/-! The retained low-one M14 return has no twelve terminal family.
The obstruction uses the accepted physical adjacent-port theorem at
time t+26 and column c-10. The original 35-step/+13 low-one caller is unchanged;
all four surviving correlated families and the complete parent remain. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenNinthReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def FourReturnCases (A L : Nat → Nat → Nat) : Prop :=
  (A 29 8=13 ∧ A 30 8=7+L 29 8 ∧
    A 31 7=10+L 30 7+L 29 8) ∨
  (A 29 8=14 ∧ L 29 8=0 ∧ A 30 8=9 ∧ A 31 7=12+L 30 7) ∨
  (A 29 8=17 ∧ A 30 8=15+L 29 8 ∧
    A 31 7=8+L 30 7+L 29 8 ∧ 2≤L 30 7+L 29 8+L 31 7) ∨
  (A 29 8=18 ∧ A 30 8=17+L 29 8 ∧
    A 31 7=10+L 30 7+L 29 8)

structure FourteenFourReturnProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthReturnProfile A L H
  not_twelve : A 29 8≠12
  cases : FourReturnCases A L
  coefficients : A 29 8=13 ∨ A 29 8=14 ∨ A 29 8=17 ∨ A 29 8=18

theorem first228_m14_twelve_return_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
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
      Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
      FourteenFourReturnProfile A L H := by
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
  have profiles := first228_m14_ninth_return
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  have p : FourteenNinthReturnProfile A L H := profiles.2.2
  have excluded : A 29 8≠12 := by
    intro selected
    have ports := p.twelve_ports selected
    have bh268 := (r.bounds 26 (by decide) 8).2.2
    have bh278 := (r.bounds 27 (by decide) 8).2.2
    have high269 : H 26 9=(A 26 9+H 26 8)/10 :=
      r.high 26 (by decide) 9 (by decide) (by decide)
    have high279 : H 27 9=(A 27 9+H 27 8)/10 :=
      r.high 27 (by decide) 9 (by decide) (by decide)
    have h269 : H 26 9=1 := by
      rw [ports.coefficient269] at high269
      omega
    have h279 : H 27 9=0 := by
      rw [ports.coefficient279] at high279
      omega
    have l279 : L 27 9=0 := by
      have same := p.same298
      have doubled := p.step279
      have six := ports.coefficient279
      omega
    have margin : origin (t+26)≤c-10 := by
      have bound := ho (t+26) (by omega) (by omega)
      omega
    have nextColumn : c-10+1=c-9 := by
      have bound := ho (t+26) (by omega) (by omega)
      omega
    apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
      Q hQ rotation (t+26) (c-10) (by omega) margin (by omega)
    · exact ports.coefficient2610
    · simpa only [L,nextColumn] using ports.inlet269
    · simpa only [H,nextColumn] using h269
    · simpa only [L,nextColumn,Nat.add_assoc] using l279
    · simpa only [H,nextColumn,Nat.add_assoc] using h279
  have cases : FourReturnCases A L := by
    rcases p.cases with first | rest
    · exact False.elim (excluded first.1)
    · exact rest
  have coefficients : A 29 8=13 ∨ A 29 8=14 ∨ A 29 8=17 ∨ A 29 8=18 := by
    rcases cases with ⟨x13,_rest⟩ | ⟨x14,_rest⟩ | ⟨x17,_rest⟩ | ⟨x18,_rest⟩
    · exact Or.inl x13
    · exact Or.inr (Or.inl x14)
    · exact Or.inr (Or.inr (Or.inl x17))
    · exact Or.inr (Or.inr (Or.inr x18))
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenFourReturnProfile A L H
  exact ⟨profiles.1,profiles.2.1,⟨p,excluded,cases,coefficients⟩⟩

#print axioms UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded.first228_m14_twelve_return_excluded
end UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded

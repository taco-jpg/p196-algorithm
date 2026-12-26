import P196.UniformSixRelaxationProbe.Query22NinthDepthRules
import P196.UniformSixRelaxationProbe.Query22TwoLapFiniteModel

/-! Three observed laps on the same arrays. The overlapping ninth-depth
windows cover source rows 0 through 34 and terminal row 35. No hidden
coefficient or carry is identified between laps. -/
namespace UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  current : Query22NinthDepthRules.Rules A L H
  shifted : Query22NinthDepthRules.Rules
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)

def Values (A : Nat → Nat → Nat) : Prop :=
  Query22TwoLapFiniteModel.Values A ∧
    Query22TwoLapFiniteModel.Values (fun i d => A (i+12) d)

def Inlets (L : Nat → Nat → Nat) : Prop :=
  Query22TwoLapFiniteModel.Inlets L ∧
    Query22TwoLapFiniteModel.Inlets (fun i d => L (i+12) d)

theorem Rules.bounds {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
  by_cases hs : i≤22
  · exact r.current.bounds i hs d
  · have hj : i-12≤22 := by omega
    have he : i-12+12=i := by omega
    simpa only [he] using r.shifted.bounds (i-12) hj d

theorem Rules.low {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) (hd : 1≤d) (hdmax : d≤8) :
    L i d=(A i (d+1)+L i (d+1))/10 := by
  by_cases hs : i≤22
  · exact r.current.low i hs d hd hdmax
  · have hj : i-12≤22 := by omega
    have he : i-12+12=i := by omega
    simpa only [he] using r.shifted.low (i-12) hj d hd hdmax

theorem Rules.high {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    H i d=(A i d+H i (d-1))/10 := by
  by_cases hs : i≤22
  · exact r.current.high i hs d hd hdmax
  · have hj : i-12≤22 := by omega
    have he : i-12+12=i := by omega
    simpa only [he] using r.shifted.high (i-12) hj d hd hdmax

theorem Rules.even {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (heven : i%2=0)
    (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10 := by
  by_cases hs : i≤22
  · exact r.current.even i hs heven d hd hdmax
  · have hj : i-12≤22 := by omega
    have hp : (i-12)%2=0 := by omega
    have he : i-12+12=i := by omega
    have hn : i-12+1+12=i+1 := by omega
    simpa only [he, hn] using r.shifted.even (i-12) hj hp d hd hdmax

theorem Rules.odd {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤33) (hodd : i%2=1)
    (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10 := by
  by_cases hs : i≤21
  · exact r.current.odd i hs hodd d hd hdmax
  · have hj : i-12≤21 := by omega
    have hp : (i-12)%2=1 := by omega
    have he : i-12+12=i := by omega
    have hn : i-12+1+12=i+1 := by omega
    simpa only [he, hn] using r.shifted.odd (i-12) hj hp d hd hdmax

theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  exact ⟨Query22NinthDepthRules.normalized_rules A L H r.current rotation,
    Query22NinthDepthRules.normalized_rules _ _ _ r.shifted rotation⟩

theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+10≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  refine ⟨Query22NinthDepthRules.fields_rules E h t c (by omega) hc heven ?_, ?_⟩
  · intro u hu hv
    exact ho u hu (by omega)
  · have htime : (t+12)+23≤T := by omega
    have hparity : (t+12)%2=0 := by omega
    have horigin : ∀ u, t+12≤u → u≤(t+12)+23 → origin u+10≤c := by
      intro u hu hv
      exact ho u (by omega) (by omega)
    have hshift : ∀ i : Nat, t+(i+12)=(t+12)+i := by
      intro i
      omega
    have hA :
        (fun i d => Fields.column E (t+(i+12)) (c-d)) =
          (fun i d => Fields.column E ((t+12)+i) (c-d)) := by
      funext i d
      exact congrArg (fun u => Fields.column E u (c-d)) (hshift i)
    have hL :
        (fun i d => Fields.inlet E (t+(i+12)) (c-d)) =
          (fun i d => Fields.inlet E ((t+12)+i) (c-d)) := by
      funext i d
      exact congrArg (fun u => Fields.inlet E u (c-d)) (hshift i)
    have hH :
        (fun i d => Fields.high E (t+(i+12)) (c-d)) =
          (fun i d => Fields.high E ((t+12)+i) (c-d)) := by
      funext i d
      exact congrArg (fun u => Fields.high E u (c-d)) (hshift i)
    rw [hA, hL, hH]
    exact Query22NinthDepthRules.fields_rules E h (t+12) c
      htime hc hparity horigin

theorem first228_rules (Q : Nat → List Nat) (hQ : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+10≤c) :
    Rules (fun i d => Fields.column (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.high (edge228 Q) (t+i) (c-d)) := by
  exact fields_rules (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+35)) t c
    (Nat.le_refl _) hc heven ho

theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+10≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation

theorem first228_normalized_rules (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+10≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (first228_rules Q hQ t c hc heven ho) rotation

#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.Rules.bounds
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.Rules.low
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.Rules.high
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.Rules.even
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.Rules.odd
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.normalized_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.fields_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.first228_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.fields_normalized_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules.first228_normalized_rules
end UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules

import P196.UniformSixRelaxationProbe.Query22ThirdLapPartialProfile

/-! Necessary prehistory of the terminal43 uppermost placement.
The complete original36 observation profile is reused without reproof.
No new forward search, future observation or boundary carry is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0TerminalClockFortyThreePrehistory
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapNinthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure WindowPrehistory (A L H : Nat → Nat → Nat) : Prop where
  original : Query22ThirdLapPartialProfile.PartialProfile A L
  previousFourth : A 34 4=8
  priorFifthLower : 4≤A 33 5
  priorFifthSumUpper : A 33 5+L 33 5≤9
  priorFourthHigh : H 33 4=0
  previousFifthLower : 8≤A 34 5

theorem last_fifth_from_partial {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (p : Query22ThirdLapPartialProfile.PartialProfile A L) :
    WindowPrehistory A L H := by
  rcases p.fourth with ⟨_,_,_,_,_,_,_,_,_,a334,a344⟩
  rcases p.odd_fourth with ⟨_,_,_,_,l334⟩
  rcases p.middle_fifth with ⟨_,_,_,_,_,_,a325⟩
  have lower : 4≤A 33 5 := by
    have equation : A 33 5=(A 32 5+L 32 5)%10+
        (A 32 6+H 32 5)%10 :=
      r.even 32 (by decide) (by decide) 5 (by decide) (by decide)
    have bit : L 32 5≤1 := (r.bounds 32 (by decide) 5).2.1
    clear r p a334 a344 l334
    omega
  have small : A 33 5+L 33 5≤9 := by
    have equation : L 33 4=(A 33 5+L 33 5)/10 :=
      r.low 33 (by decide) 4 (by decide) (by decide)
    clear r p a334 a344 a325 lower
    omega
  have high : H 33 4=0 := by
    have equation : H 33 4=(A 33 4+H 33 3)/10 :=
      r.high 33 (by decide) 4 (by decide) (by decide)
    have bit : H 33 3≤1 := (r.bounds 33 (by decide) 3).2.2
    clear r p a344 l334 a325 lower small
    omega
  have previous : 8≤A 34 5 := by
    have equation : A 34 5=(A 33 5+L 33 5)%10+
        (A 33 5+H 33 4)%10 :=
      r.odd 33 (by decide) (by decide) 5 (by decide) (by decide)
    clear r p a334 a344 l334 a325
    omega
  exact ⟨p,a344,lower,small,high,previous⟩

theorem observed_last_fifth {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    WindowPrehistory A L H :=
  last_fifth_from_partial r
    (Query22ThirdLapPartialProfile.third_lap_partial_profile r values inlets)

/-- The normalized constraints keep the raw fourth/fifth correlation. -/
theorem raw_previous_ports (rotation fourth fifth : Nat)
    (fourthEq : normalizeCoefficient rotation fourth=8)
    (fifthLower : 8≤normalizeCoefficient rotation fifth) :
    (fourth=8 ∧ 8≤fifth) ∨ (fourth=10 ∧ fifth≤10) := by
  by_cases even : rotation%2=0
  · left
    simpa only [normalizeCoefficient,if_pos even] using
      And.intro fourthEq fifthLower
  · right
    have four : 18-fourth=8 := by
      simpa only [normalizeCoefficient,if_neg even] using fourthEq
    have five : 8≤18-fifth := by
      simpa only [normalizeCoefficient,if_neg even] using fifthLower
    omega

theorem first228_phase43_seventh_prehistory
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (phase : (t+35)%152=43)
    (position : c=displacement (t+35)+7)
    (values : Values
      (fun i d => normalizeCoefficient rotation
        (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation
        (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    let A := fun i d => normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+i) (c-d))
    let L := fun i d => normalizeInlet rotation
      (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H := fun i d => normalizeInlet rotation
      (Fields.high (edge228 Q) (t+i) (c-d))
    WindowPrehistory A L H ∧
      ((Fields.column (edge228 Q) (t+34) (c-4)=8 ∧
          8≤Fields.column (edge228 Q) (t+34) (c-5)) ∨
       (Fields.column (edge228 Q) (t+34) (c-4)=10 ∧
          Fields.column (edge228 Q) (t+34) (c-5)≤10)) := by
  have even : t%2=0 := by omega
  have displacement5 : displacement (t+35)=origin (t+35)+5 := by
    unfold origin displacement
    omega
  have margin : ∀ u, t≤u → u≤t+35 → origin u+10≤c := by
    intro u hu hv
    have same : origin u=origin (t+35) := by
      unfold origin displacement
      omega
    omega
  have rules := Query22ThirdObservedLapNinthRules.first228_normalized_rules
    Q hQ rotation t c hc even margin
  have result := observed_last_fifth rules values inlets
  exact ⟨result,raw_previous_ports rotation
    (Fields.column (edge228 Q) (t+34) (c-4))
    (Fields.column (edge228 Q) (t+34) (c-5))
    result.previousFourth result.previousFifthLower⟩

#print axioms last_fifth_from_partial
#print axioms observed_last_fifth
#print axioms raw_previous_ports
#print axioms first228_phase43_seventh_prehistory
end UniformSixRelaxationProbe.Query22C0TerminalClockFortyThreePrehistory

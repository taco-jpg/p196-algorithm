import P196.X07AdaptiveZeros.ExceptionalSeventhZeroPairFinite
import P196.X07AdaptiveZeros.ExceptionalFifthActual

/-! Actual two additional inverse levels. All ports come from complete rows. -/
namespace X07AdaptiveZeros.ExceptionalSeventhZeroPair
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse
set_option Elab.async false

def higherStateAt (q7 q6 q5 q4 q3 : Nat → Nat)
    (L7 L M i phase : Nat) : State :=
  ⟨ExceptionalFifth.stateAt q5 q4 q3 L M i phase,
    carry q6 i,carry q6 (L-i),q7 (i-1),carry q7 i,carry q7 (L7-i)⟩

theorem actual_higher_outputs
    (q7 q6 q5 q4 q3 : Nat → Nat) (L7 L M i phase : Nat)
    (hL : L=L7+1) (ha7 : Admissible L7 q7) (ha6 : Admissible L q6)
    (he6 : q6=nextColumns q7 L7) (he5 : q5=nextColumns q6 L)
    (hg7 : carry q7 L7=1) (hg6 : carry q6 L=0)
    (hi0 : 1≤i) (hi : i<L7) :
    sixth (higherStateAt q7 q6 q5 q4 q3 L7 L M i phase) (q7 i)=q6 i ∧
    fifth (higherStateAt q7 q6 q5 q4 q3 L7 L M i phase) (q7 i)
      (carry q6 (L-1-i))=q5 i := by
  let z := higherStateAt q7 q6 q5 q4 q3 L7 L M i phase
  have hd := folded_delay_update q7 L7 (i-1) (by omega) ha7.2.2.2.1
  rw [show i-1+1=i by omega,show L7-1-(i-1)=L7-i by omega] at hd
  have h6 : sixth z (q7 i)=q6 i := by
    rw [he6,folded_emission_overflow q7 L7 i hi hg7,hd]
    rfl
  have h5 : fifth z (q7 i) (carry q6 (L-1-i))=q5 i := by
    unfold fifth
    rw [h6,he5,folded_emission_no_overflow q6 L i (by omega) ha6.2.2.2.1 hg6]
    rfl
  exact ⟨h6,h5⟩

theorem actual_higher_cell
    (q7 q6 q5 q4 q3 q2 : Nat → Nat) (L7 L M i phase : Nat)
    (hL : L=L7+1) (hM : M=L+1)
    (ha7 : Admissible L7 q7) (ha6 : Admissible L q6)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he6 : q6=nextColumns q7 L7) (he5 : q5=nextColumns q6 L)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg7 : carry q7 L7=1) (hg6 : carry q6 L=0)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hi0 : 1≤i) (hi : i<L7) (move : Bool)
    (hlegal : move=true ∨ canHold phase)
    (hout : q2 i=if move then tile phase else 9) :
    Cell (higherStateAt q7 q6 q5 q4 q3 L7 L M i phase) (q7 i)
      (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i))
      (carry q6 (L-1-i)) (carry q7 (L7-1-i)) move ∧
    next (higherStateAt q7 q6 q5 q4 q3 L7 L M i phase) (q7 i)
      (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i))
      (carry q6 (L-1-i)) (carry q7 (L7-1-i)) move =
        higherStateAt q7 q6 q5 q4 q3 L7 L M (i+1)
          (chosenPhase (ExceptionalFifth.stateAt q5 q4 q3 L M i phase) move) := by
  let z := higherStateAt q7 q6 q5 q4 q3 L7 L M i phase
  obtain ⟨h6,h5⟩ := actual_higher_outputs q7 q6 q5 q4 q3 L7 L M i phase
    hL ha7 ha6 he6 he5 hg7 hg6 hi0 hi
  have hc7 := folded_carry_transition q7 L7 i hi ha7.2.2.2.1
  have hc6 := folded_carry_transition q6 L i (by omega) ha6.2.2.2.1
  have hb := ExceptionalFifth.actual_cell q5 q4 q3 q2 L M i phase hM
    ha5 ha4 ha3 he4 he3 he2 hg5 hg4 hg3 hi0 (by omega)
  refine ⟨?_,?_⟩
  · change z.high7=C (q7 i) (carry q7 (L7-1-i)) ∧
      z.high6=C (sixth z (q7 i)) (carry q6 (L-1-i)) ∧
      FifthStep z.base (fifth z (q7 i) (carry q6 (L-1-i)))
        (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i)) move
    refine ⟨hc7.2,?_,?_,?_⟩
    · rw [h6]
      exact hc6.2
    · exact hlegal
    · rw [h5]
      have hcell := hb.2.2.1
      rw [hout] at hcell
      exact hcell
  · change State.mk
      (ExceptionalFifth.next (ExceptionalFifth.stateAt q5 q4 q3 L M i phase)
        (fifth z (q7 i) (carry q6 (L-1-i)))
        (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i))
        (chosenPhase (ExceptionalFifth.stateAt q5 q4 q3 L M i phase) move))
      ((sixth z (q7 i)+carry q6 i)/10) (carry q6 (L-1-i))
      (q7 i) ((q7 i+carry q7 i)/10) (carry q7 (L7-1-i)) =
      State.mk
        (ExceptionalFifth.stateAt q5 q4 q3 L M (i+1)
          (chosenPhase (ExceptionalFifth.stateAt q5 q4 q3 L M i phase) move))
        (carry q6 (i+1)) (carry q6 (L-(i+1))) (q7 (i+1-1))
        (carry q7 (i+1)) (carry q7 (L7-(i+1)))
    rw [h5,h6,hb.2.2.2,←hc6.1,←hc7.1,
      show L-1-i=L-(i+1) by omega,
      show L7-1-i=L7-(i+1) by omega,show i+1-1=i by omega]


theorem actual_higher_centre
    (q7 q6 q5 q4 q3 q2 : Nat → Nat) (L7 L M s phase : Nat)
    (hs : 2≤s) (hL7 : L7=2*s+1) (hL : L=2*s+2) (hM : M=2*s+3)
    (ha7 : Admissible L7 q7) (ha6 : Admissible L q6)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he6 : q6=nextColumns q7 L7) (he5 : q5=nextColumns q6 L)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg7 : carry q7 L7=1) (hg6 : carry q6 L=0)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hend : (phase=1 ∧ q2 s=14 ∧ q2 (s+1)=8) ∨
      (phase=2 ∧ q2 s=13 ∧ q2 (s+1)=18)) :
    Centre (higherStateAt q7 q6 q5 q4 q3 L7 L M s phase) (q7 s) := by
  subst L7
  subst L
  subst M
  let z := higherStateAt q7 q6 q5 q4 q3 (2*s+1) (2*s+2) (2*s+3) s phase
  obtain ⟨h6,h5⟩ := actual_higher_outputs q7 q6 q5 q4 q3
    (2*s+1) (2*s+2) (2*s+3) s phase (by omega) ha7 ha6
    he6 he5 hg7 hg6 (by omega) (by omega)
  have hmirror : q6 (s+1)=q6 s := by
    have h := ha6.2.2.2.1 (s+1) (by omega)
    simpa only [show 2*s+2-1-(s+1)=s by omega] using h
  have hin : carry q6 (2*s+2-1-s)=C (q6 s) (carry q6 s) := by
    rw [show 2*s+2-1-s=s+1 by omega]
    rfl
  have h5centre : fifth z (q7 s) (C (sixth z (q7 s)) z.low6)=q5 s := by
    rw [h6]
    change fifth z (q7 s) (C (q6 s) (carry q6 s))=q5 s
    rw [←hin]
    exact h5
  have hb := ExceptionalFifth.actual_centre q5 q4 q3 q2
    (2*s+2) (2*s+3) s phase hs rfl rfl ha5 ha4 ha3 he4 he3 he2
    hg5 hg4 hg3 hend
  change Centre z (q7 s)
  refine ⟨?_,?_,?_,?_⟩
  · exact ha7.2.2.2.2 s (by omega) (by omega)
  · change carry q7 (2*s+1-s)=(q7 s+carry q7 s)/10
    rw [show 2*s+1-s=s+1 by omega]
    rfl
  · rw [h6]
    change carry q6 (2*s+2-s)=
      (q6 s+(q6 s+carry q6 s)/10)/10
    rw [show 2*s+2-s=(s+1)+1 by omega,carry,hmirror]
    rfl
  · rw [h5centre]
    exact hb

#print axioms actual_higher_outputs
#print axioms actual_higher_cell
#print axioms actual_higher_centre
end X07AdaptiveZeros.ExceptionalSeventhZeroPair

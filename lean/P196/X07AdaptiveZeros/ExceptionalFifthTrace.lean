import P196.X07AdaptiveZeros.ExceptionalFifthFinite
import P196.X07AdaptiveZeros.ThirdPredecessorRoute

/-! Actual three-level carry trace. The source grows, then two rows
preserve their common width. The existing Route is read on the third
output, with all ports supplied by the same complete physical rows. -/
namespace X07AdaptiveZeros.ExceptionalFifth
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse
set_option Elab.async false

def stateAt (q5 q4 q3 : Nat → Nat) (L M i phase : Nat) : State :=
  ⟨phase,carry q3 i,carry q3 (M-i),carry q4 i,carry q4 (M-i),
    q5 (i-1),carry q5 i,carry q5 (L-i)⟩

theorem actual_cell
    (q5 q4 q3 q2 : Nat → Nat) (L M i phase : Nat)
    (hLM : M=L+1)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hi0 : 1≤i) (hi : i<L) :
    fourth (stateAt q5 q4 q3 L M i phase) (q5 i)=q4 i ∧
    third (stateAt q5 q4 q3 L M i phase) (q5 i) (carry q4 (M-1-i))=q3 i ∧
    Cell (stateAt q5 q4 q3 L M i phase) (q5 i)
      (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i)) (q2 i) ∧
    ∀ phase', next (stateAt q5 q4 q3 L M i phase) (q5 i)
      (carry q3 (M-1-i)) (carry q4 (M-1-i)) (carry q5 (L-1-i)) phase' =
        stateAt q5 q4 q3 L M (i+1) phase' := by
  have hc5 := folded_carry_transition q5 L i hi ha5.2.2.2.1
  have hc4 := folded_carry_transition q4 M i (by omega) ha4.2.2.2.1
  have hc3 := folded_carry_transition q3 M i (by omega) ha3.2.2.2.1
  have hdelay := folded_delay_update q5 L (i-1) (by omega) ha5.2.2.2.1
  rw [show i-1+1=i by omega,show L-1-(i-1)=L-i by omega] at hdelay
  have hx4 : fourth (stateAt q5 q4 q3 L M i phase) (q5 i)=q4 i := by
    rw [he4,folded_emission_overflow q5 L i hi hg5,hdelay]
    rfl
  have hx3 : third (stateAt q5 q4 q3 L M i phase) (q5 i)
      (carry q4 (M-1-i))=q3 i := by
    unfold third
    rw [hx4,he3,folded_emission_no_overflow q4 M i (by omega) ha4.2.2.2.1 hg4]
    rfl
  have hout : routeOutput (stateAt q5 q4 q3 L M i phase) (q5 i)
      (carry q3 (M-1-i)) (carry q4 (M-1-i))=q2 i := by
    unfold routeOutput
    rw [hx3,he2,folded_emission_no_overflow q3 M i (by omega) ha3.2.2.2.1 hg3]
    rfl
  refine ⟨hx4,hx3,?_,?_⟩
  · refine ⟨hc5.2,?_,?_,hout⟩
    · change carry q4 (M-i)=
        (fourth (stateAt q5 q4 q3 L M i phase) (q5 i)+carry q4 (M-1-i))/10
      rw [hx4]
      exact hc4.2
    · change carry q3 (M-i)=
        (third (stateAt q5 q4 q3 L M i phase) (q5 i)
          (carry q4 (M-1-i))+carry q3 (M-1-i))/10
      rw [hx3]
      exact hc3.2
  · intro phase'
    change State.mk phase'
      ((third (stateAt q5 q4 q3 L M i phase) (q5 i)
        (carry q4 (M-1-i))+carry q3 i)/10)
      (carry q3 (M-1-i))
      ((fourth (stateAt q5 q4 q3 L M i phase) (q5 i)+carry q4 i)/10)
      (carry q4 (M-1-i)) (q5 i) ((q5 i+carry q5 i)/10)
      (carry q5 (L-1-i)) =
      State.mk phase' (carry q3 (i+1)) (carry q3 (M-(i+1)))
        (carry q4 (i+1)) (carry q4 (M-(i+1))) (q5 (i+1-1))
        (carry q5 (i+1)) (carry q5 (L-(i+1)))
    rw [hx3,hx4,←hc3.1,←hc4.1,←hc5.1,
      show M-1-i=M-(i+1) by omega,show L-1-i=L-(i+1) by omega,
      show i+1-1=i by omega]

/-- Forward reachability and backward positivity along the existing Route. -/
theorem actual_route_trace
    (q5 q4 q3 q2 : Nat → Nat) (L M lo n phase finalPhase : Nat)
    (hLM : M=L+1)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hlo : 1≤lo) (hbound : lo+n≤L)
    (hr : Route phase (interval q2 lo n) finalPhase)
    (hstart : Reach (stateAt q5 q4 q3 L M lo phase)) :
    Reach (stateAt q5 q4 q3 L M (lo+n) finalPhase) ∧
      (Good (stateAt q5 q4 q3 L M (lo+n) finalPhase) →
        Good (stateAt q5 q4 q3 L M lo phase) ∧
        ∀ i, lo≤i → i<lo+n → 0<q5 i) := by
  induction n generalizing lo phase with
  | zero =>
    change Route phase [] finalPhase at hr
    cases hr
    refine ⟨?_,?_⟩
    · simpa only [Nat.add_zero] using hstart
    · intro hgood
      refine ⟨?_,?_⟩
      · simpa only [Nat.add_zero] using hgood
      · intro i hi hj
        omega
  | succ n ih =>
    have hi : lo<L := by omega
    have hc := actual_cell q5 q4 q3 q2 L M lo phase hLM ha5 ha4 ha3
      he4 he3 he2 hg5 hg4 hg3 hlo hi
    have ha := ha5.2.2.1 lo hi
    have h3 := carry_bounded q3 M ha3.2.2.1 (M-1-lo) (by omega)
    have h4 := carry_bounded q4 M ha4.2.2.1 (M-1-lo) (by omega)
    have h5 := carry_bounded q5 L ha5.2.2.1 (L-1-lo) (by omega)
    change Route phase (q2 lo::interval q2 (lo+1) n) finalPhase at hr
    have hstep : ∃ phase',
        Route phase' (interval q2 (lo+1) n) finalPhase ∧
        Reach (next (stateAt q5 q4 q3 L M lo phase) (q5 lo)
          (carry q3 (M-1-lo)) (carry q4 (M-1-lo)) (carry q5 (L-1-lo)) phase') ∧
        (Good (next (stateAt q5 q4 q3 L M lo phase) (q5 lo)
          (carry q3 (M-1-lo)) (carry q4 (M-1-lo)) (carry q5 (L-1-lo)) phase') →
          Good (stateAt q5 q4 q3 L M lo phase) ∧ 0<q5 lo) := by
      rcases route_cons_cases phase finalPhase (q2 lo) (interval q2 (lo+1) n) hr with h|h
      · have hcell := hc.2.2.1
        rw [h.1] at hcell
        have hf := ExceptionalFifth.hold (stateAt q5 q4 q3 L M lo phase) (q5 lo)
          (carry q3 (M-1-lo)) (carry q4 (M-1-lo)) (carry q5 (L-1-lo))
          hstart ha h3 h4 h5 h.2.1 hcell
        exact ⟨phase,h.2.2,hf⟩
      · have hcell := hc.2.2.1
        rw [h.1] at hcell
        have hf := ExceptionalFifth.move (stateAt q5 q4 q3 L M lo phase) (q5 lo)
          (carry q3 (M-1-lo)) (carry q4 (M-1-lo)) (carry q5 (L-1-lo))
          hstart ha h3 h4 h5 hcell
        exact ⟨tick phase,h.2,hf⟩
    obtain ⟨phase',hroute,hreach,hback⟩ := hstep
    rw [hc.2.2.2 phase'] at hreach hback
    have htail := ih (lo:=lo+1) (phase:=phase') (by omega) (by omega) hroute hreach
    rw [show lo+1+n=lo+(n+1) by omega] at htail
    refine ⟨htail.1,?_⟩
    intro hgood
    obtain ⟨hnextGood,hpositive⟩ := htail.2 hgood
    obtain ⟨hprevGood,hpos⟩ := hback hnextGood
    refine ⟨hprevGood,?_⟩
    intro i hi0 hi1
    by_cases heq : i=lo
    · simpa only [heq] using hpos
    · exact hpositive i (by omega) (by omega)

#print axioms actual_cell
#print axioms actual_route_trace
end X07AdaptiveZeros.ExceptionalFifth


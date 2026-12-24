import P196.SpatialFourRigidity.PhysicalCore
import P196.SpatialFourRigidity.PeriodFree.Fields

/-! Finite direct-time consumer of the already checked seven-state certificate.
The moving-frame edges are arbitrary. Every source bound and transition is
used strictly before T; the last row in the eight-time window is only read.
Public wave arithmetic and the finite rank certificates are reused unchanged. -/
namespace SpatialFourRigidity.PeriodFree.Physical
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PhysicalCore (phase wave_reset phase_next phase_parity)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem column_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.column E t c≤18 :=
  h.coefficient_bound t htime (c-origin t)
theorem inlet_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.inlet E t c≤1 :=
  h.low_bound t htime (c-origin t)
theorem high_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.high E t c≤1 :=
  h.high_bound t htime (c-origin t)

theorem inlet_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.inlet E t (c+1)=(Fields.column E t c+Fields.inlet E t c)/10 := by
  have hj : c-origin t<(E t).J.length := by
    have hw := h.width t htime
    omega
  have he := lowCarry_step (E t) (c-origin t) hj
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [Fields.inlet,Fields.column,hi] using he

theorem high_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.high E t c=(Fields.column E t c+Fields.high E t (c+1))/10 := by
  have hj : c-origin t<(E t).J.length := by
    have hw := h.width t htime
    omega
  have he := highCarry_step (E t) (c-origin t) hj
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [Fields.high,Fields.column,hi] using he

theorem column_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) (hc : c<M)
    (ho : origin t+1≤c) (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (Fields.column E t (c-growth t)+Fields.high E t (c-growth t+1))%10 := by
  simpa only [Fields.column,Fields.inlet,Fields.high] using h.transition t htime c hc ho hn

def actualState (E : Nat → MWEdge) (t c : Nat) : State :=
  ⟨Fields.column E t (c-1),Fields.column E t c,Fields.inlet E t (c-1)⟩

private theorem reference_here (r t c : Nat) :
    wave (phase r t c).val=reference r t c := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem reference_next (r t c : Nat) :
    wave ((phase r t c).val+1)=reference r (t+1) c := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem reference_right (r t c : Nat) :
    wave ((phase r t c).val+2)=reference r t (c+1) := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem ports {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M) (ho : origin t+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2)) :
    Fields.inlet E t c=(Fields.column E t (c-1)+Fields.inlet E t (c-1))/10 ∧
    Fields.inlet E t (c+1)=(Fields.column E t c+
      (Fields.column E t (c-1)+Fields.inlet E t (c-1))/10)/10 ∧
    Fields.high E t (c+1)=wave (phase r t (c+1)).val/10 ∧
    Fields.high E t c=(Fields.column E t c+wave (phase r t (c+1)).val/10)/10 ∧
    Fields.high E t (c+2)=wave ((phase r t (c+1)).val+2)/10 := by
  have hc0 : c-1+1=c := by omega
  have hl0 := inlet_step E h t (c-1) htime (by omega) (by omega)
  rw [hc0] at hl0
  have hl1 := inlet_step E h t c htime (by omega) (by omega)
  rw [hl0] at hl1
  have hh0 := high_step E h t (c+1) htime (by omega) (by omega)
  rw [hq,← reference_here] at hh0
  rw [wave_reset _ _ (high_bound E h t (c+1+1) htime)] at hh0
  have hh1 := high_step E h t c htime (by omega) (by omega)
  rw [hh0] at hh1
  have hh2 := high_step E h t (c+2) htime hc (by omega)
  rw [hr,show reference r t (c+2)=wave ((phase r t (c+1)).val+2) from
    (by simpa only [Nat.add_assoc] using (reference_right r t (c+1)).symm)] at hh2
  rw [wave_reset _ _ (high_bound E h t (c+2+1) htime)] at hh2
  exact ⟨hl0,hl1,hh0,hh1,hh2⟩

/-- The graph's source equation is read from the actual next value of the
known right column. Both high carries are forced by the real nonneutral
bulk coefficients, rather than supplied independently. -/
theorem actual_valid {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2))
    (hq' : Fields.column E (t+1) (c+1)=reference r (t+1) (c+1)) :
    Valid (phase r t (c+1)) (actualState E t c) := by
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports E h r t c htime hc ho hq hr
  refine ⟨column_bound E h t (c-1) htime,column_bound E h t c htime,inlet_bound E h t (c-1) htime,?_⟩
  have he := column_step E h t (c+1) htime (by omega) (by omega) (by omega)
  rw [hq',← reference_next] at he
  rw [hq,← reference_here,hl1] at he
  have hp := phase_parity r t (c+1)
  by_cases hparity : t%2=0
  · have hg : growth t=1 := by unfold growth; omega
    have heven : (phase r t (c+1)).val%2=0 := by omega
    rw [hg,show c+1-1=c by omega,hh0] at he
    simpa only [actualState,highX,heven,ite_true] using he.symm
  · have hg : growth t=0 := by unfold growth; omega
    have hodd : ¬(phase r t (c+1)).val%2=0 := by omega
    rw [hg,Nat.sub_zero,show c+1+1=c+2 by omega,hh2,hq,← reference_here] at he
    simpa only [actualState,hodd,ite_false] using he.symm

/-- The two unknown columns evolve coherently. The only relaxed value is
the actual high digit of the next earlier column, which lies in0..9. -/
theorem actual_edge {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2))
    (hv : Valid (phase r t (c+1)) (actualState E t c))
    (hv' : Valid (phase r (t+1) (c+1)) (actualState E (t+1) c)) :
    Edge (phase r t (c+1)) (actualState E t c) (actualState E (t+1) c) := by
  refine ⟨hv,by simpa only [phase_next] using hv',?_⟩
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports E h r t c htime hc ho hq hr
  let d := (Fields.column E t (c-2)+Fields.high E t (c-1))%10
  refine ⟨d,Nat.mod_lt _ (by decide),?_,?_⟩
  · have he := column_step E h t c htime (by omega) (by omega) (by omega)
    rw [hl0] at he
    have hp := phase_parity r t (c+1)
    by_cases hparity : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextX,lowX,highZ,hpar,ite_true] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,hh0] at he
      simpa only [actualState,nextX,lowX,highX,hpar,ite_false] using he
  · have he := column_step E h t (c-1) htime (by omega) (by omega) (by omega)
    have hp := phase_parity r t (c+1)
    by_cases hparity : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1-1=c-2 by omega,show c-2+1=c-1 by omega] at he
      simpa only [actualState,nextZ,lowZ,hpar,ite_true,d] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextZ,lowZ,highZ,hpar,ite_false] using he

/-- Finite phase-tracked backward propagation on arbitrary actual edge data.
Only the seven source times are bounded; the eighth time is a target read.
The known interval has eight times and the conclusion is three steps in. -/
theorem physical_predecessor {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (r t c : Nat) (hT : t+7≤T) (hc : c+2<M)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+2≤c)
    (hb : ∀ u, t≤u → u≤t+7 →
      Fields.column E u (c+1)=reference r u (c+1) ∧
      Fields.column E u (c+2)=reference r u (c+2)) :
    Fields.column E (t+3) c=reference r (t+3) c := by
  let P := fun i => phase r (t+i) (c+1)
  let S := fun i => actualState E (t+i) c
  have hv : ∀ i, i≤6 → Valid (P i) (S i) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have h1 := hb (t+i+1) (by omega) (by omega)
    exact actual_valid E h r (t+i) c (by omega) hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 h1.1
  have he : ∀ i, i<6 → Edge (P i) (S i) (S (i+1)) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have hstep := actual_edge E h r (t+i) c (by omega) hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 (hv i (by omega)) (by
        simpa only [P,S,Nat.add_assoc] using hv (i+1) (by omega))
    simpa only [P,S,Nat.add_assoc] using hstep
  have hf := center_forced P S
    (by intro i hi; simpa only [P,Nat.add_assoc] using phase_next r (t+i) (c+1))
    hv he
  change Fields.column E (t+3) c=wave ((phase r (t+3) (c+1)).val+6) at hf
  rw [hf]
  apply wave_congr
  dsimp only [phase,reference]
  omega

#print axioms column_step
#print axioms actual_valid
#print axioms actual_edge
#print axioms physical_predecessor
end SpatialFourRigidity.PeriodFree.Physical

import P196.SpatialFourRigidity.Local
import P196.SpatialFourRigidity.Coordinates
import P196.SpatialFourRigidity.ColumnLaws

/-! Bind the finite predecessor certificate to the original accepted
moving-frame recurrence, including every actual copy trim. -/
namespace SpatialFourRigidity.PhysicalCore
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def inlet (Q : Nat → List Nat) (t c : Nat) : Nat :=
  lowCarry (edge228 Q t) (c-origin t)
def high (Q : Nat → List Nat) (t c : Nat) : Nat :=
  highCarry (edge228 Q t) (c-origin t)

theorem column_bound {M : Nat} (Q : Nat → List Nat)
    (h : ColumnLaws Q M) (t c : Nat) : column Q t c≤18 :=
  h.coefficient_bound t (c-origin t)
theorem inlet_bound {M : Nat} (Q : Nat → List Nat)
    (h : ColumnLaws Q M) (t c : Nat) : inlet Q t c≤1 :=
  h.low_bound t (c-origin t)
theorem high_bound {M : Nat} (Q : Nat → List Nat)
    (h : ColumnLaws Q M) (t c : Nat) : high Q t c≤1 :=
  h.high_bound t (c-origin t)

theorem inlet_step (Q : Nat → List Nat) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (ho : origin t≤c) :
    inlet Q t (c+1)=(column Q t c+inlet Q t c)/10 := by
  have he := lowCarry_step (edge228 Q t) (c-origin t) (physical_index Q M t c hw hc)
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [inlet,column,hi] using he

theorem high_step (Q : Nat → List Nat) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (ho : origin t≤c) :
    high Q t c=(column Q t c+high Q t (c+1))/10 := by
  have he := highCarry_step (edge228 Q t) (c-origin t) (physical_index Q M t c hw hc)
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [high,column,hi] using he

theorem column_step {M : Nat} (Q : Nat → List Nat)
    (h : ColumnLaws Q M) (t c : Nat) (hc : c<M)
    (ho : origin t+1≤c) (hn : origin (t+1)≤c) :
    column Q (t+1) c =
      (column Q t c+inlet Q t c)%10+
      (column Q t (c-growth t)+high Q t (c-growth t+1))%10 := by
  simpa only [column,inlet,high] using h.transition t c hc ho hn

private theorem wave_values_data : ∀ p : Phase,
    wave p.val=7 ∨ wave p.val=8 ∨ wave p.val=17 ∨ wave p.val=15 ∨
    wave p.val=11 ∨ wave p.val=10 ∨ wave p.val=1 ∨ wave p.val=3 := by
  decide +kernel

theorem wave_reset (t b : Nat) (hb : b≤1) : (wave t+b)/10=wave t/10 := by
  have hm : wave t=wave (t%8) := wave_congr (by omega)
  rcases wave_values_data ⟨t%8,Nat.mod_lt _ (by decide)⟩ with h|h|h|h|h|h|h|h
  all_goals rw [← hm] at h; rw [h]; omega

def phase (r t c : Nat) : Phase := ⟨(t+2*c+2*r)%8,Nat.mod_lt _ (by decide)⟩
def actualState (Q : Nat → List Nat) (t c : Nat) : State :=
  ⟨column Q t (c-1),column Q t c,inlet Q t (c-1)⟩

theorem phase_next (r t c : Nat) : phase r (t+1) c=next (phase r t c) := by
  apply Fin.ext
  dsimp only [phase,next]
  omega

theorem phase_parity (r t c : Nat) : (phase r t c).val%2=t%2 := by
  dsimp only [phase]
  omega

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

private theorem ports {M : Nat} (Q : Nat → List Nat) (h : ColumnLaws Q M) (r t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c+2<M) (ho : origin t+2≤c)
    (hq : column Q t (c+1)=reference r t (c+1))
    (hr : column Q t (c+2)=reference r t (c+2)) :
    inlet Q t c=(column Q t (c-1)+inlet Q t (c-1))/10 ∧
    inlet Q t (c+1)=(column Q t c+
      (column Q t (c-1)+inlet Q t (c-1))/10)/10 ∧
    high Q t (c+1)=wave (phase r t (c+1)).val/10 ∧
    high Q t c=(column Q t c+wave (phase r t (c+1)).val/10)/10 ∧
    high Q t (c+2)=wave ((phase r t (c+1)).val+2)/10 := by
  have hc0 : c-1+1=c := by omega
  have hl0 := inlet_step Q M t (c-1) hw (by omega) (by omega)
  rw [hc0] at hl0
  have hl1 := inlet_step Q M t c hw (by omega) (by omega)
  rw [hl0] at hl1
  have hh0 := high_step Q M t (c+1) hw (by omega) (by omega)
  rw [hq,← reference_here] at hh0
  rw [wave_reset _ _ (high_bound Q h t (c+1+1))] at hh0
  have hh1 := high_step Q M t c hw (by omega) (by omega)
  rw [hh0] at hh1
  have hh2 := high_step Q M t (c+2) hw hc (by omega)
  rw [hr,show reference r t (c+2)=wave ((phase r t (c+1)).val+2) from
    (by simpa only [Nat.add_assoc] using (reference_right r t (c+1)).symm)] at hh2
  rw [wave_reset _ _ (high_bound Q h t (c+2+1))] at hh2
  exact ⟨hl0,hl1,hh0,hh1,hh2⟩

/-- The graph's source equation is read from the actual next value of the
known right column. Both high carries are forced by the real nonneutral
bulk coefficients, rather than supplied independently. -/
theorem actual_valid {M : Nat} (Q : Nat → List Nat) (h : ColumnLaws Q M) (r t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : column Q t (c+1)=reference r t (c+1))
    (hr : column Q t (c+2)=reference r t (c+2))
    (hq' : column Q (t+1) (c+1)=reference r (t+1) (c+1)) :
    Valid (phase r t (c+1)) (actualState Q t c) := by
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports Q h r t c hw hc ho hq hr
  refine ⟨column_bound Q h t (c-1),column_bound Q h t c,inlet_bound Q h t (c-1),?_⟩
  have he := column_step Q h t (c+1) (by omega) (by omega) (by omega)
  rw [hq',← reference_next] at he
  rw [hq,← reference_here,hl1] at he
  have hp := phase_parity r t (c+1)
  by_cases ht : t%2=0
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
theorem actual_edge {M : Nat} (Q : Nat → List Nat) (h : ColumnLaws Q M) (r t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : column Q t (c+1)=reference r t (c+1))
    (hr : column Q t (c+2)=reference r t (c+2))
    (hv : Valid (phase r t (c+1)) (actualState Q t c))
    (hv' : Valid (phase r (t+1) (c+1)) (actualState Q (t+1) c)) :
    Edge (phase r t (c+1)) (actualState Q t c) (actualState Q (t+1) c) := by
  refine ⟨hv,by simpa only [phase_next] using hv',?_⟩
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports Q h r t c hw hc ho hq hr
  let d := (column Q t (c-2)+high Q t (c-1))%10
  refine ⟨d,Nat.mod_lt _ (by decide),?_,?_⟩
  · have he := column_step Q h t c (by omega) (by omega) (by omega)
    rw [hl0] at he
    have hp := phase_parity r t (c+1)
    by_cases ht : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextX,lowX,highZ,hpar,ite_true] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,hh0] at he
      simpa only [actualState,nextX,lowX,highX,hpar,ite_false] using he
  · have he := column_step Q h t (c-1) (by omega) (by omega) (by omega)
    have hp := phase_parity r t (c+1)
    by_cases ht : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1-1=c-2 by omega,show c-2+1=c-1 by omega] at he
      simpa only [actualState,nextZ,lowZ,hpar,ite_true,d] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextZ,lowZ,highZ,hpar,ite_false] using he

/-- Exact phase-tracked spatial-four backward propagation on original
physical columns. The known interval has eight times; the conclusion lies
three steps from its beginning. Unknown columns are never assumed periodic. -/
theorem physical_predecessor {M : Nat} (Q : Nat → List Nat) (h : ColumnLaws Q M)
    (r t c : Nat) (hw : WidthAtLeast Q M) (hc : c+2<M)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+2≤c)
    (hb : ∀ u, t≤u → u≤t+7 →
      column Q u (c+1)=reference r u (c+1) ∧
      column Q u (c+2)=reference r u (c+2)) :
    column Q (t+3) c=reference r (t+3) c := by
  let P := fun i => phase r (t+i) (c+1)
  let S := fun i => actualState Q (t+i) c
  have hv : ∀ i, i≤6 → Valid (P i) (S i) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have h1 := hb (t+i+1) (by omega) (by omega)
    exact actual_valid Q h r (t+i) c hw hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 h1.1
  have he : ∀ i, i<6 → Edge (P i) (S i) (S (i+1)) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have hstep := actual_edge Q h r (t+i) c hw hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 (hv i (by omega)) (by
        simpa only [P,S,Nat.add_assoc] using hv (i+1) (by omega))
    simpa only [P,S,Nat.add_assoc] using hstep
  have hf := center_forced P S
    (by intro i hi; simpa only [P,Nat.add_assoc] using phase_next r (t+i) (c+1))
    hv he
  change column Q (t+3) c=wave ((phase r (t+3) (c+1)).val+6) at hf
  rw [hf]
  apply wave_congr
  dsimp only [phase,reference]
  omega

#print axioms column_step
#print axioms actual_valid
#print axioms actual_edge
#print axioms physical_predecessor
end SpatialFourRigidity.PhysicalCore


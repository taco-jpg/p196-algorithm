import P196.UniformSixRelaxationProbe.StationaryTripleCycle
import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields
import P196.UniformCapGluing.SixChecker

/-! A finite actual stream projects into the full symbolic triple Step.
All four row fields and the inward inlet are shared actual projections.
Target Valid uses its own next boundary edge. No saved-graph membership,
SCC coverage, hidden temporal period, or all-time fixed-column claim occurs. -/
namespace UniformSixRelaxationProbe.FinitePhysicalTripleProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def phase6 (t : Nat) : StationaryTripleCycle.Phase := ⟨t%6,Nat.mod_lt _ (by decide)⟩

/-- No coordinate is chosen independently at the next time. -/
def actualRow (E : Nat → MWEdge) (t K : Nat) : StationaryTripleCycle.Row :=
  ⟨Fields.column E t K,Fields.column E t (K+1),
    Fields.column E t (K+2),Fields.column E t (K-1),
    Fields.inlet E t (K-1)⟩

private theorem phase6_parity (t : Nat) : (phase6 t).val%2=t%2 := by
  change (t%6)%2=t%2
  exact Nat.mod_mod_of_dvd t (by decide : 2∣6)

private theorem phase6_next (t : Nat) : StationaryTripleCycle.next (phase6 t)=phase6 (t+1) := by
  apply Fin.ext
  change (t%6+1)%6=(t+1)%6
  omega

private theorem uniform_phase6 (t : Nat) : StationaryTripleCycle.uniform (phase6 t).val=StationaryTripleCycle.uniform t := by
  simp only [StationaryTripleCycle.uniform,phase6,Nat.mod_mod]

private theorem uniform_phase6_next (t : Nat) :
    StationaryTripleCycle.uniform ((phase6 t).val+1)=StationaryTripleCycle.uniform (t+1) := by
  have hi : ((phase6 t).val+1)%6=(t+1)%6 := by
    change (t%6+1)%6=(t+1)%6
    omega
  simp only [StationaryTripleCycle.uniform,hi]

/-- The accepted absolute-column transition, split by its actual growth. -/
private theorem stationary_step {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t<T) (hc : c<M) (ho : origin t+1≤c)
    (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (if t%2=0 then
        (Fields.column E t (c-1)+Fields.high E t c)%10
       else (Fields.column E t c+Fields.high E t (c+1))%10) := by
  have hs := Physical.column_step E h t c ht hc ho hn
  by_cases he : t%2=0
  · have hg : growth t=1 := by unfold growth; omega
    have hi : c-1+1=c := by omega
    simpa only [hg,hi,if_pos he] using hs
  · have hg : growth t=0 := by unfold growth; omega
    simpa only [hg,Nat.sub_zero,if_neg he] using hs

/-- Every symbolic carry is the corresponding carry of this same source.
The two known source columns reset both high carries used at the boundary. -/
private theorem row_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K)
    (hu0 : Fields.column E t (K+3)=StationaryTripleCycle.uniform t)
    (hu1 : Fields.column E t (K+4)=StationaryTripleCycle.uniform t) :
    Fields.inlet E t K=StationaryTripleCycle.lowWCarry (actualRow E t K) ∧
    Fields.inlet E t (K+1)=StationaryTripleCycle.lowZCarry (actualRow E t K) ∧
    Fields.inlet E t (K+2)=StationaryTripleCycle.lowXCarry (actualRow E t K) ∧
    Fields.inlet E t (K+3)=
      ((actualRow E t K).x+StationaryTripleCycle.lowXCarry (actualRow E t K))/10 ∧
    Fields.high E t K=StationaryTripleCycle.highWCarry (phase6 t) (actualRow E t K) ∧
    Fields.high E t (K+1)=StationaryTripleCycle.highZCarry (phase6 t) (actualRow E t K) ∧
    Fields.high E t (K+2)=StationaryTripleCycle.highXCarry (phase6 t) (actualRow E t K) ∧
    Fields.high E t (K+3)=StationaryTripleCycle.uniform t/10 ∧
    Fields.high E t (K+4)=StationaryTripleCycle.uniform t/10 := by
  have hi : K-1+1=K := by omega
  have hlw0 : Fields.inlet E t (K-1+1)=
      (Fields.column E t (K-1)+Fields.inlet E t (K-1))/10 :=
    Physical.inlet_step E h t (K-1) ht (by omega) (by omega)
  rw [hi] at hlw0
  have hlw : Fields.inlet E t K=StationaryTripleCycle.lowWCarry (actualRow E t K) := hlw0
  have hlz0 : Fields.inlet E t (K+1)=
      (Fields.column E t K+Fields.inlet E t K)/10 :=
    Physical.inlet_step E h t K ht (by omega) (by omega)
  rw [hlw] at hlz0
  have hlz : Fields.inlet E t (K+1)=StationaryTripleCycle.lowZCarry (actualRow E t K) := hlz0
  have hlx0 : Fields.inlet E t (K+2)=
      (Fields.column E t (K+1)+Fields.inlet E t (K+1))/10 :=
    Physical.inlet_step E h t (K+1) ht (by omega) (by omega)
  rw [hlz] at hlx0
  have hlx : Fields.inlet E t (K+2)=StationaryTripleCycle.lowXCarry (actualRow E t K) := hlx0
  have hlu : Fields.inlet E t (K+3)=
      (Fields.column E t (K+2)+Fields.inlet E t (K+2))/10 :=
    Physical.inlet_step E h t (K+2) ht (by omega) (by omega)
  rw [hlx] at hlu
  have hhu : Fields.high E t (K+3)=StationaryTripleCycle.uniform t/10 := by
    have hs : Fields.high E t (K+3)=
        (Fields.column E t (K+3)+Fields.high E t (K+4))/10 :=
      Physical.high_step E h t (K+3) ht (by omega) (by omega)
    rw [hu0] at hs
    exact hs.trans (six_reset 0 t _ (Physical.high_bound E h t (K+4) ht))
  have hhr : Fields.high E t (K+4)=StationaryTripleCycle.uniform t/10 := by
    have hs : Fields.high E t (K+4)=
        (Fields.column E t (K+4)+Fields.high E t (K+5))/10 :=
      Physical.high_step E h t (K+4) ht (by omega) (by omega)
    rw [hu1] at hs
    exact hs.trans (six_reset 0 t _ (Physical.high_bound E h t (K+5) ht))
  have hhx0 : Fields.high E t (K+2)=
      (Fields.column E t (K+2)+Fields.high E t (K+3))/10 :=
    Physical.high_step E h t (K+2) ht (by omega) (by omega)
  rw [hhu] at hhx0
  have hhx : Fields.high E t (K+2)=StationaryTripleCycle.highXCarry (phase6 t) (actualRow E t K) := by
    change Fields.high E t (K+2)=
      (Fields.column E t (K+2)+StationaryTripleCycle.uniform (phase6 t).val/10)/10
    rw [uniform_phase6]
    exact hhx0
  have hhz0 : Fields.high E t (K+1)=
      (Fields.column E t (K+1)+Fields.high E t (K+2))/10 :=
    Physical.high_step E h t (K+1) ht (by omega) (by omega)
  rw [hhx] at hhz0
  have hhz : Fields.high E t (K+1)=StationaryTripleCycle.highZCarry (phase6 t) (actualRow E t K) := hhz0
  have hhw0 : Fields.high E t K=
      (Fields.column E t K+Fields.high E t (K+1))/10 :=
    Physical.high_step E h t K ht (by omega) (by omega)
  rw [hhz] at hhw0
  have hhw : Fields.high E t K=StationaryTripleCycle.highWCarry (phase6 t) (actualRow E t K) := hhw0
  exact ⟨hlw,hlz,hlx,hlu,hhw,hhz,hhx,hhu,hhr⟩

/-- Valid is read from the actual next value of the known right column.
Only the source row supplies bounds; its next boundary row may equal T. -/
theorem fields_valid {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+1≤T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K+3)
    (hu0 : Fields.column E t (K+3)=StationaryTripleCycle.uniform t)
    (hu1 : Fields.column E t (K+4)=StationaryTripleCycle.uniform t)
    (huN : Fields.column E (t+1) (K+3)=StationaryTripleCycle.uniform (t+1)) :
    StationaryTripleCycle.Valid (phase6 t) (actualRow E t K) := by
  have ht0 : t<T := by omega
  rcases row_ports E h t K ht0 hK ho hu0 hu1 with
    ⟨_hlw,_hlz,_hlx,hlu,_hhw,_hhz,_hhx,hhu,hhr⟩
  have hi : K+3-1=K+2 := by omega
  have eu : Fields.column E (t+1) (K+3)=
      (Fields.column E t (K+3)+Fields.inlet E t (K+3))%10+
      (if t%2=0 then
        (Fields.column E t (K+2)+Fields.high E t (K+3))%10
       else (Fields.column E t (K+3)+Fields.high E t (K+4))%10) := by
    simpa only [hi] using
      stationary_step E h t (K+3) ht0 (by omega) (by omega) hn
  rw [huN,hu0,hlu,hhu,hhr] at eu
  unfold StationaryTripleCycle.Valid
  refine ⟨Physical.column_bound E h t K ht0,
    Physical.column_bound E h t (K+1) ht0,
    Physical.column_bound E h t (K+2) ht0,
    Physical.column_bound E h t (K-1) ht0,
    Physical.inlet_bound E h t (K-1) ht0,?_⟩
  simpa only [phase6_parity,uniform_phase6,uniform_phase6_next,actualRow] using eu.symm

/-- The same actual row at t+1 is both the target of this edge and the
source of target Valid. Its boundary update uses the edge t+1 to t+2. -/
theorem fields_step {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+2≤T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)+1≤K)
    (hN : origin (t+2)≤K+3)
    (hu0 : Fields.column E t (K+3)=StationaryTripleCycle.uniform t)
    (hu1 : Fields.column E t (K+4)=StationaryTripleCycle.uniform t)
    (hv0 : Fields.column E (t+1) (K+3)=StationaryTripleCycle.uniform (t+1))
    (hv1 : Fields.column E (t+1) (K+4)=StationaryTripleCycle.uniform (t+1))
    (hvN : Fields.column E (t+2) (K+3)=StationaryTripleCycle.uniform (t+2)) :
    StationaryTripleCycle.Step (phase6 t) (actualRow E t K) (actualRow E (t+1) K) := by
  have ht0 : t<T := by omega
  have hs := fields_valid E h t K (by omega) hK ho (by omega) hu0 hu1 hv0
  have hd := fields_valid E h (t+1) K (by omega) hK hn hN hv0 hv1 hvN
  rcases row_ports E h t K ht0 hK ho hu0 hu1 with
    ⟨hlw,hlz,hlx,_hlu,hhw,hhz,hhx,_hhu,_hhr⟩
  have ew : Fields.column E (t+1) K=
      (Fields.column E t K+Fields.inlet E t K)%10+
      (if t%2=0 then
        (Fields.column E t (K-1)+Fields.high E t K)%10
       else (Fields.column E t K+Fields.high E t (K+1))%10) :=
    stationary_step E h t K ht0 (by omega) ho (by omega)
  rw [hlw,hhw,hhz] at ew
  have hi1 : K+1-1=K := by omega
  have ez : Fields.column E (t+1) (K+1)=
      (Fields.column E t (K+1)+Fields.inlet E t (K+1))%10+
      (if t%2=0 then
        (Fields.column E t K+Fields.high E t (K+1))%10
       else (Fields.column E t (K+1)+Fields.high E t (K+2))%10) := by
    simpa only [hi1] using
      stationary_step E h t (K+1) ht0 (by omega) (by omega) (by omega)
  rw [hlz,hhz,hhx] at ez
  have hi2 : K+2-1=K+1 := by omega
  have ex : Fields.column E (t+1) (K+2)=
      (Fields.column E t (K+2)+Fields.inlet E t (K+2))%10+
      (if t%2=0 then
        (Fields.column E t (K+1)+Fields.high E t (K+2))%10
       else (Fields.column E t (K+2)+Fields.high E t (K+3))%10) := by
    simpa only [hi2] using
      stationary_step E h t (K+2) ht0 (by omega) (by omega) (by omega)
  have hhu : Fields.high E t (K+3)=StationaryTripleCycle.uniform (phase6 t).val/10 := by
    rw [uniform_phase6]
    exact _hhu
  rw [hlx,hhx,hhu] at ex
  unfold StationaryTripleCycle.Step
  refine ⟨hs,?_,?_,?_,?_⟩
  · rw [phase6_next]
    exact hd
  · simpa only [StationaryTripleCycle.nextW,phase6_parity,actualRow] using ew
  · simpa only [StationaryTripleCycle.nextZ,phase6_parity,actualRow] using ez
  · simpa only [StationaryTripleCycle.nextX,phase6_parity,actualRow] using ex

/-- n shared symbolic edges from a finite actual stream. The additional
boundary row verifies the final source Valid. Both right source columns
are prescribed through row n; only the first right column is read at n+1. -/
theorem fields_finite_projection {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s n K : Nat)
    (ht : s+n+1≤T) (hK : K+5<M)
    (ho : ∀ j, j≤n+1 → origin (s+j)+1≤K)
    (hu : ∀ j, j≤n →
      Fields.column E (s+j) (K+3)=StationaryTripleCycle.uniform (s+j) ∧
      Fields.column E (s+j) (K+4)=StationaryTripleCycle.uniform (s+j))
    (huN : Fields.column E (s+n+1) (K+3)=StationaryTripleCycle.uniform (s+n+1)) :
    ∀ j, j<n →
      StationaryTripleCycle.Step (phase6 (s+j)) (actualRow E (s+j) K)
        (actualRow E (s+j+1) K) := by
  intro j hj
  have ho0 : origin (s+j)+1≤K := ho j (by omega)
  have ho1 : origin (s+j+1)+1≤K := ho (j+1) (by omega)
  have ho2 : origin (s+j+2)+1≤K := ho (j+2) (by omega)
  have hu0 := hu j (by omega)
  have hu1 := hu (j+1) (by omega)
  have hu2 : Fields.column E (s+j+2) (K+3)=StationaryTripleCycle.uniform (s+j+2) := by
    by_cases hj2 : j+2≤n
    · exact (hu (j+2) hj2).1
    · have hi : s+j+2=s+n+1 := by omega
      rw [hi]
      exact huN
  exact fields_step E h (s+j) K (by omega) hK ho0 ho1 (by omega)
    hu0.1 hu0.2 hu1.1 hu1.2 hu2

/-- Original First228 supplies the finite laws. Uniform-right data and
the actual absolute-coordinate origin margins remain explicit premises. -/
theorem first228_finite_projection
    (Q : Nat → List Nat) (h : First228 Q) (s n K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j≤n+1 → origin (s+j)+1≤K)
    (hu : ∀ j, j≤n →
      Fields.column (edge228 Q) (s+j) (K+3)=StationaryTripleCycle.uniform (s+j) ∧
      Fields.column (edge228 Q) (s+j) (K+4)=StationaryTripleCycle.uniform (s+j))
    (huN : Fields.column (edge228 Q) (s+n+1) (K+3)=StationaryTripleCycle.uniform (s+n+1)) :
    ∀ j, j<n →
      StationaryTripleCycle.Step (phase6 (s+j)) (actualRow (edge228 Q) (s+j) K)
        (actualRow (edge228 Q) (s+j+1) K) := by
  exact fields_finite_projection (edge228 Q)
    (First228Fields.first228_column_laws Q h (s+n+1))
    s n K (Nat.le_refl _) hK ho hu huN

#print axioms fields_valid
#print axioms fields_step
#print axioms fields_finite_projection
#print axioms first228_finite_projection
end UniformSixRelaxationProbe.FinitePhysicalTripleProjection

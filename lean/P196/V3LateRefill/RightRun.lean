import P196.V3LateRefill.RightRefund

/-! Exact continuation of the attained RIGHT cap through physical phases
12, 13, and 14. These statements preserve the actual normalization carries
and distinguish the nonstandard phase14 port. They supply no LEFT-port
hypothesis, original whole-word splice, or returning cycle. -/
namespace V3LateRefill.RightRun
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport
open V3LateRefill.RightRefund
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def cap13 : List Nat := [11,6,10,6,2,1,2,6]
def cap14 : List Nat := [2,14,0,13,4,2,4,12]
def core14 : List Nat := [12,7,5,4,8,6,6,7]
def port14 : List Nat := [4,5,5]

theorem canonical_phase0 :
    highCarry 12 afterAbsorbed=0 ∧ exitLow 12 afterAbsorbed=0 ∧
    capNext 12 afterAbsorbed=cap13 ∧ capPort 12 afterAbsorbed=V 13 := by
  decide +kernel

/-- The actual phase0 cap maps to cap13 with an accepted genuine V port. -/
theorem phase0_data (t : Nat) (ht : t%6=0) :
    highCarry t afterAbsorbed=0 ∧ exitLow t afterAbsorbed=0 ∧
    capNext t afterAbsorbed=cap13 ∧ capPort t afterAbsorbed=V (t+1) := by
  have hm : t%6=12%6 := by omega
  have hv : V (t+1)=V 13 := by
    have h : (t+1)%6=13%6 := by omega
    simp only [V,h]
  rw [high_congr t 12 afterAbsorbed hm,exit_congr t 12 afterAbsorbed hm,
    next_congr t 12 afterAbsorbed hm,port_congr t 12 afterAbsorbed hm,hv]
  exact canonical_phase0

theorem canonical_phase1 :
    highCarry 13 cap13=1 ∧ exitLow 13 cap13=0 ∧
    capNext 13 cap13=cap14 ∧ capPort 13 cap13=V 14 := by
  decide +kernel

/-- The actual phase1 cap maps to cap14. Its high carry is one and its
low exit is zero; both refer to the complete finite cap13 word. -/
theorem phase1_data (t : Nat) (ht : t%6=1) :
    highCarry t cap13=1 ∧ exitLow t cap13=0 ∧
    capNext t cap13=cap14 ∧ capPort t cap13=V (t+1) := by
  have hm : t%6=13%6 := by omega
  have hv : V (t+1)=V 14 := by
    have h : (t+1)%6=14%6 := by omega
    simp only [V,h]
  rw [high_congr t 13 cap13 hm,exit_congr t 13 cap13 hm,
    next_congr t 13 cap13 hm,port_congr t 13 cap13 hm,hv]
  exact canonical_phase1

theorem canonical_phase2 :
    highCarry 14 cap14=0 ∧ exitLow 14 cap14=1 ∧
    capNext 14 cap14=core14 ∧ capPort 14 cap14=port14 ∧ port14≠V 15 := by
  decide +kernel

/-- The actual phase2 output has the nonstandard port14. Its mismatch
with the genuine V tile must be handled by a complete physical splice. -/
theorem phase2_data (t : Nat) (ht : t%6=2) :
    highCarry t cap14=0 ∧ exitLow t cap14=1 ∧
    capNext t cap14=core14 ∧ capPort t cap14=port14 ∧ port14≠V (t+1) := by
  have hm : t%6=14%6 := by omega
  have hv : V (t+1)=V 15 := by
    have h : (t+1)%6=15%6 := by omega
    simp only [V,h]
  rw [high_congr t 14 cap14 hm,exit_congr t 14 cap14 hm,
    next_congr t 14 cap14 hm,port_congr t 14 cap14 hm,hv]
  exact canonical_phase2

theorem bounds :
    (∀ z∈cap13,z≤18) ∧ (∀ z∈cap14,z≤18) ∧
    (∀ z∈core14++port14,z≤18) := by
  decide +kernel

#print axioms phase0_data
#print axioms phase1_data
#print axioms phase2_data
#print axioms bounds
end V3LateRefill.RightRun

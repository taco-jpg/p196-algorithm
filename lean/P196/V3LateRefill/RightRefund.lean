import P196.V3PostRefillContinuation.AbsorbedPair

/-! Exact RIGHT-side data for the attained parameter-four phase-nine
refund and its following actual cap maps.  The corresponding original
LEFT ports and source reserves remain separate physical obligations. -/
namespace V3LateRefill.RightRefund
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport
open V3PostRefillContinuation.AbsorbedPair
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem next_congr (s t : Nat) (R : List Nat) (h : s%6=t%6) :
    capNext s R=capNext t R := by
  have hp : s%2=t%2 := by omega
  simp only [capNext,capOdd,capEven,capIn,highCarry,rightCarry,h,hp]

private theorem port_congr (s t : Nat) (R : List Nat) (h : s%6=t%6) :
    capPort s R=capPort t R := by
  have hp : s%2=t%2 := by omega
  simp only [capPort,rightPort,evenRightPort,capIn,highCarry,rightCarry,V,h,hp]

private theorem high_congr (s t : Nat) (R : List Nat) (h : s%6=t%6) :
    highCarry s R=highCarry t R := by
  simp only [highCarry,rightCarry,h]

private theorem exit_congr (s t : Nat) (R : List Nat) (h : s%6=t%6) :
    exitLow s R=exitLow t R := by
  simp only [exitLow,capIn,highCarry,rightCarry,h]

def sourceCap : List Nat := capNext 8 (cap2 4)
def refundCap : List Nat := [10,15,10,9,5]
def absorbCore : List Nat := [0,7,7,0,15]
def absorbPort : List Nat := [9,5,2]
def absorbedCap : List Nat := absorbCore++absorbPort
def afterAbsorbed : List Nat := [1,14,14,1,10,9,11,4]

theorem source_value : sourceCap=[4,5,7,15,9,2,2,5,5] := by
  decide +kernel

theorem source_reached (s : Nat) (hs : s%6=0) :
    capNext (s+8) (cap2 4)=sourceCap := by
  exact next_congr (s+8) 8 (cap2 4) (by omega)

theorem canonical_refund :
    highCarry 9 sourceCap=0 ∧ exitLow 9 sourceCap=0 ∧
    capNext 9 sourceCap=[9]++(refundCap++V 10) ∧
    capPort 9 sourceCap=V 10 := by
  decide +kernel

/-- Exact attained phase3 refund: one leading nine and two complete V
tiles in the whole cap-plus-port output. The LEFT port stays separate. -/
theorem actual_refund (t : Nat) (ht : t%6=3) :
    highCarry t sourceCap=0 ∧ exitLow t sourceCap=0 ∧
    capNext t sourceCap=[9]++(refundCap++V (t+1)) ∧
    capPort t sourceCap=V (t+1) := by
  have hm : t%6=9%6 := by omega
  have hv : V (t+1)=V 10 := by
    have h : (t+1)%6=10%6 := by omega
    simp only [V,h]
  rw [high_congr t 9 sourceCap hm,exit_congr t 9 sourceCap hm,
    next_congr t 9 sourceCap hm,port_congr t 9 sourceCap hm,hv]
  exact canonical_refund

theorem canonical_absorption :
    highCarry 10 refundCap=1 ∧ exitLow 10 refundCap=0 ∧
    capNext 10 refundCap=absorbCore ∧
    capPort 10 refundCap=absorbPort ∧ absorbPort≠V 11 := by
  decide +kernel

theorem actual_absorption (t : Nat) (ht : t%6=4) :
    highCarry t refundCap=1 ∧ exitLow t refundCap=0 ∧
    capNext t refundCap=absorbCore ∧
    capPort t refundCap=absorbPort ∧ absorbPort≠V (t+1) := by
  have hm : t%6=10%6 := by omega
  have hv : V (t+1)=V 11 := by
    have h : (t+1)%6=11%6 := by omega
    simp only [V,h]
  rw [high_congr t 10 refundCap hm,exit_congr t 10 refundCap hm,
    next_congr t 10 refundCap hm,port_congr t 10 refundCap hm,hv]
  exact canonical_absorption

theorem canonical_after_absorption :
    highCarry 11 absorbedCap=0 ∧ exitLow 11 absorbedCap=0 ∧
    capNext 11 absorbedCap=afterAbsorbed ∧ capPort 11 absorbedCap=V 12 := by
  decide +kernel

theorem actual_after_absorption (t : Nat) (ht : t%6=5) :
    highCarry t absorbedCap=0 ∧ exitLow t absorbedCap=0 ∧
    capNext t absorbedCap=afterAbsorbed ∧ capPort t absorbedCap=V (t+1) := by
  have hm : t%6=11%6 := by omega
  have hv : V (t+1)=V 12 := by
    have h : (t+1)%6=12%6 := by omega
    simp only [V,h]
  rw [high_congr t 11 absorbedCap hm,exit_congr t 11 absorbedCap hm,
    next_congr t 11 absorbedCap hm,port_congr t 11 absorbedCap hm,hv]
  exact canonical_after_absorption

theorem bounds :
    (∀ z∈sourceCap,z≤18) ∧ (∀ z∈refundCap,z≤18) ∧
    (∀ z∈absorbedCap,z≤18) ∧ (∀ z∈afterAbsorbed,z≤18) := by
  decide +kernel

#print axioms source_value
#print axioms source_reached
#print axioms actual_refund
#print axioms actual_absorption
#print axioms actual_after_absorption
#print axioms bounds
end V3LateRefill.RightRefund

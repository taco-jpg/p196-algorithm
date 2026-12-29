import P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
import P196.NeutralNineCap.EightBulkSixteenNinePropagation

/-! A genuine even12 consequence for the original C12 branch.
The accepted phase16 scalar propagation supplier is reused. Its
phase-specific row theorem does not apply at12; the new general
even-edge transport below retains the actual frame and crop.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTwelveFifteenIncomingZero

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingTwelveFifteenIncomingTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
    `NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion.trace_twelve_incoming_one_tail))

macro "existingTwelveNineOneArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenNinePropagation
    `NeutralNineCap.EightBulkSixteenNinePropagation.leftward_one_arithmetic))

private theorem even_nine_one_left_step
    (t : Nat) (Q Z : List Nat) (edge : Accept (rightFrameAt t) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt (t+1)).lowIn i≤1)
    (parity : t%2=0) (crop : (rightFrameAt t).targetLeft.length=0)
    (j : Nat) (positive : 0<j) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt t).lowIn j=1)
    (hi : highAt Q (rightFrameAt t).highIn j=0)
    (stop : lowAt Z (rightFrameAt (t+1)).lowIn (j+1)=1) :
    cell Q (j-1)=9 ∧ lowAt Q (rightFrameAt t).lowIn (j-1)=1 ∧
    highAt Q (rightFrameAt t).highIn (j-1)=0 ∧
    lowAt Z (rightFrameAt (t+1)).lowIn j=1 := by
  have predecessor : j-1+1=j := by omega
  have previous_inside : j-1<Q.length := by omega
  have step := right_cap_interior_step t j Q Z edge positive source
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact target)
  have eqn : cell Z j=
      (cell Q j+lowAt Q (rightFrameAt t).lowIn j)%10+
      (cell Q (j-1)+highAt Q (rightFrameAt t).highIn j)%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using step
  have reduced : cell Z j=cell Q (j-1)%10 := by
    simpa only [a,lo,hi,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,Nat.zero_add] using eqn
  have low_previous := existingPhaseElevenLowSucc
    Q (rightFrameAt t).lowIn (j-1) previous_inside
  rw [predecessor] at low_previous
  have scan16 : (cell Q (j-1)+lowAt Q (rightFrameAt t).lowIn (j-1))/10=1 :=
    low_previous.symm.trans lo
  have low_target := existingPhaseElevenLowSucc
    Z (rightFrameAt (t+1)).lowIn j target
  have scan17 : (cell Z j+lowAt Z (rightFrameAt (t+1)).lowIn j)/10=1 :=
    low_target.symm.trans stop
  have bound : cell Q (j-1)≤18 := existingPhaseElevenCellBound Q edge.1 (j-1)
  have sourceBit : lowAt Q (rightFrameAt t).lowIn (j-1)≤1 :=
    existingPhaseElevenLowBound Q edge.1 (rightFrameAt t).lowIn
      (j-1) (low_in_le t)
  have forced := existingTwelveNineOneArithmetic (cell Q (j-1))
    (lowAt Q (rightFrameAt t).lowIn (j-1))
    (cell Z j) (lowAt Z (rightFrameAt (t+1)).lowIn j)
    bound sourceBit (bits j) reduced scan16 scan17
  have high_previous := existingPhaseElevenHighSucc
    Q (rightFrameAt t).highIn (j-1) previous_inside
  rw [predecessor] at high_previous
  refine ⟨forced.1,forced.2.1,?_,forced.2.2.1⟩
  simpa only [forced.1,hi] using high_previous

/-- An uncropped actual even edge transports this package to its prescribed input. -/
theorem even_nine_one_forces_initial
    (t : Nat) (Q Z : List Nat) (edge : Accept (rightFrameAt t) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt (t+1)).lowIn i≤1)
    (parity : t%2=0) (crop : (rightFrameAt t).targetLeft.length=0)
    (j : Nat) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt t).lowIn j=1)
    (hi : highAt Q (rightFrameAt t).highIn j=0)
    (stop : lowAt Z (rightFrameAt (t+1)).lowIn (j+1)=1) :
    cell Q 0=9 ∧ (rightFrameAt t).lowIn=1 := by
  let P := fun i : Nat =>
    cell Q i=9 ∧ lowAt Q (rightFrameAt t).lowIn i=1 ∧
    highAt Q (rightFrameAt t).highIn i=0 ∧
    lowAt Z (rightFrameAt (t+1)).lowIn (i+1)=1
  have initial : P j := ⟨a,lo,hi,stop⟩
  have descending : ∀ d : Nat, d≤j → P (j-d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa only [Nat.sub_zero] using initial
    | succ d ih =>
      intro hd
      have hd0 : d≤j := by omega
      have package := ih hd0
      rcases package with ⟨da,dl,dh,ds⟩
      have positive : 0<j-d := by omega
      have si : j-d<Q.length := by omega
      have ti : j-d<Z.length := by omega
      have step := even_nine_one_left_step t Q Z edge bits parity crop
        (j-d) positive si ti da dl dh ds
      have index : j-(d+1)=(j-d)-1 := by omega
      have next : (j-d)-1+1=j-d := by omega
      change P (j-(d+1))
      rw [index]
      dsimp only [P]
      simpa only [next] using step
  have zero : P 0 := by
    simpa only [Nat.sub_self] using descending j (Nat.le_refl j)
  have prescribed := zero.2.1
  change (rightFrameAt t).lowIn=1 at prescribed
  exact ⟨zero.1,prescribed⟩


private theorem actual_twelve_fifteen_low_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (first12 : tailCell k R 12 0=5)
    (high12 : tailHigh k R 12 0=0)
    (first13 : tailCell k R 13 0=15) : tailLow k R 13 0=0 := by
  have tr := actual_tail_trace k R hk h hw
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+7 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have inside (u : Nat) : j<(Q u).length := by rw [hlen]; omega
  have insideNext (u : Nat) : j+1<(Q u).length := by rw [hlen]; omega
  have next : j+1=2+(R 0).length := by dsimp only [j]; omega
  have previous : j+1-1=j := by omega
  have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
  have parity : 12%2=0 := by decide
  have step := right_cap_interior_step 12 (j+1) (Q 12) (Q 13)
    (edge 12) (by omega) (insideNext 12)
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact insideNext 13)
  have eqn : cell (Q 13) (j+1)=
      (cell (Q 12) (j+1)+lowAt (Q 12) (rightFrameAt 12).lowIn (j+1))%10+
      (cell (Q 12) j+highAt (Q 12) (rightFrameAt 12).highIn (j+1))%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true,previous] using step
  have sourceFive : cell (Q 12) (j+1)=5 := by
    simpa only [Q,next,tailCell,Nat.add_zero] using first12
  have targetFifteen : cell (Q 13) (j+1)=15 := by
    simpa only [Q,next,tailCell,Nat.add_zero] using first13
  have highNext : highAt (Q 12) (rightFrameAt 12).highIn (j+1)=0 := by
    simpa only [Q,next,tailHigh,Nat.add_zero] using high12
  have lowNextBound : lowAt (Q 12) (rightFrameAt 12).lowIn (j+1)≤1 :=
    existingPhaseElevenLowBound (Q 12) (edge 12).1
      (rightFrameAt 12).lowIn (j+1) (low_in_le 12)
  have predecessorBound : cell (Q 12) j≤18 :=
    existingPhaseElevenCellBound (Q 12) (edge 12).1 j
  have predecessorLowBound : lowAt (Q 12) (rightFrameAt 12).lowIn j≤1 :=
    existingPhaseElevenLowBound (Q 12) (edge 12).1
      (rightFrameAt 12).lowIn j (low_in_le 12)
  have scan := existingPhaseElevenLowSucc (Q 12) (rightFrameAt 12).lowIn j (inside 12)
  have remainder : cell (Q 12) j%10<10 := Nat.mod_lt _ (by decide)
  simp only [sourceFive,targetFifteen,highNext,Nat.add_zero] at eqn
  have lowNextOne : lowAt (Q 12) (rightFrameAt 12).lowIn (j+1)=1 := by omega
  have predecessorNine : cell (Q 12) j=9 := by omega
  have predecessorLowOne : lowAt (Q 12) (rightFrameAt 12).lowIn j=1 := by omega
  have highScan := existingPhaseElevenHighSucc (Q 12) (rightFrameAt 12).highIn j (inside 12)
  have predecessorHighZero : highAt (Q 12) (rightFrameAt 12).highIn j=0 := by
    simpa only [predecessorNine,highNext,Nat.reduceAdd,Nat.reduceDiv] using highScan
  have targetBits (i : Nat) : lowAt (Q 13) (rightFrameAt 13).lowIn i≤1 :=
    existingPhaseElevenLowBound (Q 13) (edge 13).1
      (rightFrameAt 13).lowIn i (low_in_le 13)
  have cases : tailLow k R 13 0=0 ∨ tailLow k R 13 0=1 := by
    have bit := tr.low_bound 13 0
    omega
  rcases cases with zero | one
  · exact zero
  · have stop : lowAt (Q 13) (rightFrameAt 13).lowIn (j+1)=1 := by
      simpa only [Q,next,tailLow,Nat.add_zero] using one
    have initial := even_nine_one_forces_initial 12 (Q 12) (Q 13)
      (edge 12) targetBits parity crop j (inside 12) (inside 13)
      predecessorNine predecessorLowOne predecessorHighZero stop
    have actualZero : (rightFrameAt 12).lowIn=0 := rfl
    omega

/-- Original C12 data with actual sixth13=15 force its entering carry0. -/
theorem returning_phase_eleven_twelve_fifteen_low_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (incoming : tailLow k R 11 0=1)
    (fifteen : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=15) :
    tailLow k R 13 0=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(cap 11 0 (by decide)).trans a0,(cap 11 1 (by decide)).trans a1,
      (cap 11 2 (by decide)).trans a2,(cap 11 3 (by decide)).trans a3,
      (cap 11 4 (by decide)).trans a4,(cap 11 5 (by decide)).trans a5⟩
  rcases existingTwelveFifteenIncomingTail
    (tailCell k R) (tailLow k R) (tailHigh k R) tr start incoming with
    ⟨_,first12,high12,_,_,_,_,_⟩
  exact actual_twelve_fifteen_low_zero k R hk h hw first12 high12
    ((cap 13 0 (by decide)).trans fifteen)

#print axioms even_nine_one_forces_initial
#print axioms returning_phase_eleven_twelve_fifteen_low_zero
end NeutralNineCap.EightBulkTwelveFifteenIncomingZero

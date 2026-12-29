import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! A dual nine propagation obstruction on the actual even16 edge.
A source nine with low1/high0 and next-row outgoing low1 propagates
left. The concrete bulk begins with5, so the package cannot occur.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSixteenNinePropagation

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

private theorem leftward_one_arithmetic (x a z b : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1)
    (step : z=x%10)
    (scan16 : (x+a)/10=1) (scan17 : (z+b)/10=1) :
    x=9 ∧ a=1 ∧ b=1 ∧ z=9 := by
  have remainder : x%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem actual_even_sixteen_left_step
    (Q Z : List Nat) (edge : Accept (rightFrameAt 16) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt 17).lowIn i≤1)
    (j : Nat) (positive : 0<j) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt 16).lowIn j=1)
    (hi : highAt Q (rightFrameAt 16).highIn j=0)
    (stop : lowAt Z (rightFrameAt 17).lowIn (j+1)=1) :
    cell Q (j-1)=9 ∧ lowAt Q (rightFrameAt 16).lowIn (j-1)=1 ∧
    highAt Q (rightFrameAt 16).highIn (j-1)=0 ∧
    lowAt Z (rightFrameAt 17).lowIn j=1 := by
  have crop : (rightFrameAt 16).targetLeft.length=0 := rfl
  have parity : 16%2=0 := by decide
  have predecessor : j-1+1=j := by omega
  have previous_inside : j-1<Q.length := by omega
  have step := right_cap_interior_step 16 j Q Z edge positive source
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact target)
  have eqn : cell Z j=
      (cell Q j+lowAt Q (rightFrameAt 16).lowIn j)%10+
      (cell Q (j-1)+highAt Q (rightFrameAt 16).highIn j)%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using step
  have reduced : cell Z j=cell Q (j-1)%10 := by
    simpa only [a,lo,hi,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,Nat.zero_add] using eqn
  have low_previous := existingPhaseElevenLowSucc
    Q (rightFrameAt 16).lowIn (j-1) previous_inside
  rw [predecessor] at low_previous
  have scan16 : (cell Q (j-1)+lowAt Q (rightFrameAt 16).lowIn (j-1))/10=1 :=
    low_previous.symm.trans lo
  have low_target := existingPhaseElevenLowSucc
    Z (rightFrameAt 17).lowIn j target
  have scan17 : (cell Z j+lowAt Z (rightFrameAt 17).lowIn j)/10=1 :=
    low_target.symm.trans stop
  have bound : cell Q (j-1)≤18 := existingPhaseElevenCellBound Q edge.1 (j-1)
  have sourceBit : lowAt Q (rightFrameAt 16).lowIn (j-1)≤1 :=
    existingPhaseElevenLowBound Q edge.1 (rightFrameAt 16).lowIn
      (j-1) (low_in_le 16)
  have forced := leftward_one_arithmetic (cell Q (j-1))
    (lowAt Q (rightFrameAt 16).lowIn (j-1))
    (cell Z j) (lowAt Z (rightFrameAt 17).lowIn j)
    bound sourceBit (bits j) reduced scan16 scan17
  have high_previous := existingPhaseElevenHighSucc
    Q (rightFrameAt 16).highIn (j-1) previous_inside
  rw [predecessor] at high_previous
  refine ⟨forced.1,forced.2.1,?_,forced.2.2.1⟩
  simpa only [forced.1,hi] using high_previous

private theorem actual_even_sixteen_boundary_contradiction
    (Q Z : List Nat) (edge : Accept (rightFrameAt 16) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt 17).lowIn i≤1)
    (head : cell Q 0≠9)
    (j : Nat) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt 16).lowIn j=1)
    (hi : highAt Q (rightFrameAt 16).highIn j=0)
    (stop : lowAt Z (rightFrameAt 17).lowIn (j+1)=1) : False := by
  let P := fun i : Nat =>
    cell Q i=9 ∧ lowAt Q (rightFrameAt 16).lowIn i=1 ∧
    highAt Q (rightFrameAt 16).highIn i=0 ∧
    lowAt Z (rightFrameAt 17).lowIn (i+1)=1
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
      have step := actual_even_sixteen_left_step Q Z edge bits
        (j-d) positive si ti da dl dh ds
      have index : j-(d+1)=(j-d)-1 := by omega
      have next : (j-d)-1+1=j-d := by omega
      change P (j-(d+1))
      rw [index]
      dsimp only [P]
      simpa only [next] using step
  have zero : P 0 := by
    simpa only [Nat.sub_self] using descending j (Nat.le_refl j)
  exact head zero.1

/-- The actual source pair [9,5] with entering low1 forces the next low0. -/
theorem returning_phase_sixteen_nine_five_low_one_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (fifth : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=9)
    (fourth : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 4=5)
    (incoming : tailLow k R 16 1=1) : tailLow k R 17 2=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have a1 : tailCell k R 16 1=9 := (cap 16 1 (by decide)).trans fifth
  have a2 : tailCell k R 16 2=5 := (cap 16 2 (by decide)).trans fourth
  let Q := fun u => fullRow k R u
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have bound (i : Nat) : tailCell k R 16 i≤18 :=
    existingPhaseElevenCellBound (Q 16) (edge 16).1 (2+(R 0).length+i)
  have h166 : tailHigh k R 16 6=1 := tr.high_end 16
  have h165 : tailHigh k R 16 5≤1 := by
    have eqn := tr.high 16 5 (by decide)
    have hb := bound 5
    simp only [Nat.reduceAdd,h166] at eqn
    omega
  have h164 : tailHigh k R 16 4≤1 := by
    have eqn := tr.high 16 4 (by decide)
    have hb := bound 4
    simp only [Nat.reduceAdd] at eqn
    omega
  have h163 : tailHigh k R 16 3≤1 := by
    have eqn := tr.high 16 3 (by decide)
    have hb := bound 3
    simp only [Nat.reduceAdd] at eqn
    omega
  have h162 : tailHigh k R 16 2=0 := by
    have eqn := tr.high 16 2 (by decide)
    simp only [Nat.reduceAdd,a2] at eqn
    omega
  have h161 : tailHigh k R 16 1=0 := by
    simpa [a1,h162] using tr.high 16 1 (by decide)
  have nextCases : tailLow k R 17 2=0 ∨ tailLow k R 17 2=1 := by
    have bit := tr.low_bound 17 2
    omega
  rcases nextCases with zero | one
  · exact zero
  · have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simp only [Q,fullRow,List.length_append,hb,hr]
    let j := 2+(R 0).length+1
    have inside (u : Nat) : j<(Q u).length := by
      rw [hlen]
      dsimp only [j]
      omega
    have targetBits (i : Nat) : lowAt (Q 17) (rightFrameAt 17).lowIn i≤1 :=
      existingPhaseElevenLowBound (Q 17) (edge 17).1 (rightFrameAt 17).lowIn
        i (low_in_le 17)
    have headFive : cell (Q 16) 0=5 := by rfl
    have notNine : cell (Q 16) 0≠9 := by omega
    have stop : lowAt (Q 17) (rightFrameAt 17).lowIn (j+1)=1 := by
      simpa only [Q,j,tailLow,Nat.add_assoc,Nat.reduceAdd] using one
    exact False.elim (actual_even_sixteen_boundary_contradiction
      (Q 16) (Q 17) (edge 16) targetBits notNine
      j (inside 16) (inside 17) a1 incoming h161 stop)

#print axioms returning_phase_sixteen_nine_five_low_one_obstruction
end NeutralNineCap.EightBulkSixteenNinePropagation

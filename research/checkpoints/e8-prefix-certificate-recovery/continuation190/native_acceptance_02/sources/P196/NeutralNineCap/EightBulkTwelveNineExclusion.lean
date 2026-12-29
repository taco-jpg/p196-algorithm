import P196.NeutralNineCap.EightBulkTwelveNineInletRefinement

/-! Actual X9 phase13 exclusion by a leftward even18 carry obstruction.
The retained inlet theorem supplies the rightmost starting package.
The complete actual even18 edge propagates the package to position0,
where the prescribed frame input is1, contradicting the forced low0.

SOURCE_ONLY_UNCOMPILED. No compiler or kernel acceptance is claimed.
Existing source providers are reused through their exact declarations.
-/
namespace NeutralNineCap.EightBulkTwelveNineExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
open NeutralNineCap.EightBulkTwelveNineForwardRefinement
open NeutralNineCap.EightBulkTwelveNineInletRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingX9MiddleZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveNineInletRefinement
    `NeutralNineCap.EightBulkTwelveNineInletRefinement.trace_middle_zero))

private theorem leftward_arithmetic (x a z b : Nat)
    (hx : x≤18) (step : z=9+(x+1)%10)
    (scan18 : (x+a)/10=0) (scan19 : (z+b)/10=0) :
    x=9 ∧ a=0 ∧ b=0 ∧ z=9 := by
  have possibilities : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨
      x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨
      x=17 ∨ x=18 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- One genuine even18 edge propagates the package left at any positive index. -/
private theorem actual_even_eighteen_left_step
    (Q Z : List Nat) (edge : Accept (rightFrameAt 18) Q Z)
    (j : Nat) (positive : 0<j) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt 18).lowIn j=0)
    (hi : highAt Q (rightFrameAt 18).highIn j=1)
    (stop : lowAt Z (rightFrameAt 19).lowIn (j+1)=0) :
    cell Q (j-1)=9 ∧ lowAt Q (rightFrameAt 18).lowIn (j-1)=0 ∧
    highAt Q (rightFrameAt 18).highIn (j-1)=1 ∧
    lowAt Z (rightFrameAt 19).lowIn j=0 := by
  have crop : (rightFrameAt 18).targetLeft.length=0 := rfl
  have parity : 18%2=0 := by decide
  have predecessor : j-1+1=j := by omega
  have previous_inside : j-1<Q.length := by omega
  have step := right_cap_interior_step 18 j Q Z edge positive source
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact target)
  have eqn : cell Z j=
      (cell Q j+lowAt Q (rightFrameAt 18).lowIn j)%10+
      (cell Q (j-1)+highAt Q (rightFrameAt 18).highIn j)%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using step
  have reduced : cell Z j=9+(cell Q (j-1)+1)%10 := by
    simpa only [a,lo,hi] using eqn
  have low_previous := existingPhaseElevenLowSucc
    Q (rightFrameAt 18).lowIn (j-1) previous_inside
  rw [predecessor] at low_previous
  have scan18 : (cell Q (j-1)+lowAt Q (rightFrameAt 18).lowIn (j-1))/10=0 :=
    low_previous.symm.trans lo
  have low_target := existingPhaseElevenLowSucc
    Z (rightFrameAt 19).lowIn j target
  have scan19 : (cell Z j+lowAt Z (rightFrameAt 19).lowIn j)/10=0 :=
    low_target.symm.trans stop
  have bound : cell Q (j-1)≤18 := existingPhaseElevenCellBound Q edge.1 (j-1)
  have forced := leftward_arithmetic (cell Q (j-1))
    (lowAt Q (rightFrameAt 18).lowIn (j-1))
    (cell Z j) (lowAt Z (rightFrameAt 19).lowIn j)
    bound reduced scan18 scan19
  have high_previous := existingPhaseElevenHighSucc
    Q (rightFrameAt 18).highIn (j-1) previous_inside
  rw [predecessor] at high_previous
  refine ⟨forced.1,forced.2.1,?_,forced.2.2.1⟩
  simpa only [forced.1,hi] using high_previous

/-- Descending through actual row indices reaches the prescribed low input.
The even-step formula is used only at positive indices, never at index0. -/
private theorem actual_even_eighteen_boundary_contradiction
    (Q Z : List Nat) (edge : Accept (rightFrameAt 18) Q Z)
    (j : Nat) (source : j<Q.length) (target : j<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt 18).lowIn j=0)
    (hi : highAt Q (rightFrameAt 18).highIn j=1)
    (stop : lowAt Z (rightFrameAt 19).lowIn (j+1)=0) : False := by
  let P := fun i : Nat =>
    cell Q i=9 ∧ lowAt Q (rightFrameAt 18).lowIn i=0 ∧
    highAt Q (rightFrameAt 18).highIn i=1 ∧
    lowAt Z (rightFrameAt 19).lowIn (i+1)=0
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
      have step := actual_even_eighteen_left_step Q Z edge
        (j-d) positive si ti da dl dh ds
      have index : j-(d+1)=(j-d)-1 := by omega
      have next : (j-d)-1+1=j-d := by omega
      change P (j-(d+1))
      rw [index]
      dsimp only [P]
      simpa only [next] using step
  have zero : P 0 := by
    simpa only [Nat.sub_self] using descending j (Nat.le_refl j)
  have at_zero : lowAt Q (rightFrameAt 18).lowIn 0=0 := zero.2.1
  have prescribed : lowAt Q (rightFrameAt 18).lowIn 0=1 := by
    rfl
  omega

/-- The entire actual X9 phase13 branch is impossible, already at width six. -/
theorem returning_phase_thirteen_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : EightBulkLateTerminalBoundary.capCell k R 13 6=9) (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3) (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7) (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) : False := by
  have inlet := returning_phase_thirteen_nine_forced_inlets
    k R hk h hw h0 h1 h2 h3 h4 h5
  rcases inlet with
    ⟨l15f,a16s,a17s,a17f,l17s,l17f,a18s,l18s,l18f,l18t,l19f,a19f,a19t⟩
  have forward := returning_phase_thirteen_nine_forward_profile
    k R hk h hw h0 h1 h2 h3 h4 h5
  have terminal := returning_phase_thirteen_nine_terminal_profile
    k R hk h hw h0 h1 h2 h3 h4 h5
  rcases forward with ⟨d0,d1,l161,a1,a2,l172,a3,a4,a5⟩
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have bound : tailCell k R 21 4≤8 := by
    simpa only [cap 21 4 (by decide)] using terminal.2.2.2.2.2.2
  have middle := existingX9MiddleZero
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (tailLow k R 15 1) (tr.low_bound 15 1)
    ((cap 17 1 (by decide)).trans a1) ((cap 17 2 (by decide)).trans a2)
    l172 ((cap 17 3 (by decide)).trans a3)
    ((cap 17 4 (by decide)).trans a4) ((cap 17 5 (by decide)).trans a5) bound
  rcases middle with ⟨q0,l171,l181,l182,b1,b2,b3,b4,b5,c2,c3,c4,c5⟩
  have b0 : tailCell k R 18 0=9 := (cap 18 0 (by decide)).trans a18s
  have h186 : tailHigh k R 18 6=0 := tr.high_end 18
  have h185 : tailHigh k R 18 5=1 := by
    simpa only [b5,h186] using tr.high 18 5 (by decide)
  have h184 : tailHigh k R 18 4=1 := by
    simpa only [b4,h185] using tr.high 18 4 (by decide)
  have h183 : tailHigh k R 18 3=1 := by
    simpa only [b3,h184] using tr.high 18 3 (by decide)
  have h182 : tailHigh k R 18 2=1 := by
    simpa only [b2,h183] using tr.high 18 2 (by decide)
  have h181 : tailHigh k R 18 1=1 := by
    simpa only [b1,h182] using tr.high 18 1 (by decide)
  have h180 : tailHigh k R 18 0=1 := by
    simpa only [b0,h181] using tr.high 18 0 (by decide)
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
  have inside (u : Nat) : j<(Q u).length := by
    rw [hlen]
    dsimp only [j]
    omega
  exact actual_even_eighteen_boundary_contradiction
    (Q 18) (Q 19) (existingPhaseElevenEdge k R hk h 18)
    j (inside 18) (inside 19) b0 l18s h180 l19f

/-- A directly usable exclusion retaining the other five original phase13 cells. -/
theorem returning_phase_thirteen_sixth_not_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15) (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7) (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) : EightBulkLateTerminalBoundary.capCell k R 13 6≠9 := by
  intro h0
  exact returning_phase_thirteen_nine_impossible k R hk h hw h0 h1 h2 h3 h4 h5

#print axioms returning_phase_thirteen_nine_impossible
#print axioms returning_phase_thirteen_sixth_not_nine
end NeutralNineCap.EightBulkTwelveNineExclusion

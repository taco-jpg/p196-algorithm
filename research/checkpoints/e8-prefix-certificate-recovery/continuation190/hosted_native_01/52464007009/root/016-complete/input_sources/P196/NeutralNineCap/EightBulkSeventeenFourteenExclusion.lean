import P196.NeutralNineCap.EightBulkTwelveNineForwardRefinement
import P196.NeutralNineCap.EightBulkLateTwentySixResidual

/-! Actual phase17 tail [14,6,5,5] exclusion using the phase26 terminal
residual. Both original incoming-low choices are excluded. The low-zero
case reuses the accepted Late theorem; the low-one case has a disjoint
actual phase21 penultimate profile. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenFourteenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentySixResidual

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSeventeenFourteenForbidden" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.trace_forbidden_seventeen))

macro "existingSeventeenFourteenTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveNineForwardRefinement
    `NeutralNineCap.EightBulkTwelveNineForwardRefinement.trace_fourteen_low_one_terminal_five))

private theorem penult_arithmetic (c m n z p : Nat)
    (hc : c≤1) (hm : m≤1) (hn : n≤1)
    (hz : z=(3+c+m)%10+(3+c)%10)
    (hp : p=(10+(z+n)/10)%10+(z+1)%10) :
    p=0 ∨ p=1 ∨ p=7 ∨ p=8 ∨ p=9 := by
  have cc : c=0 ∨ c=1 := by omega
  have mc : m=0 ∨ m=1 := by omega
  have nc : n=0 ∨ n=1 := by omega
  rcases cc with rfl | rfl
  all_goals rcases mc with rfl | rfl
  all_goals rcases nc with rfl | rfl
  all_goals simp_all

private theorem trace_fourteen_penult
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 17 2=14) (l172 : L 17 2=1)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5) :
    A 21 4=0 ∨ A 21 4=1 ∨ A 21 4=7 ∨ A 21 4=8 ∨ A 21 4=9 := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have l173 : L 17 3=1 := by simpa [a2,l172] using tr.low 17 2 (by decide)
  have l174 : L 17 4=0 := by simpa [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b2 : A 18 2=9 := by simpa [a2,l172,h173] using tr.odd 17 (by decide) 2 (by decide)
  have b3 : A 18 3=13 := by simpa [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have l184 : L 18 4=1 := by
    have eqn := tr.low 18 3 (by decide)
    have bit := tr.low_bound 18 3
    simp only [b3,Nat.reduceAdd,Nat.reduceDiv] at eqn
    omega
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c3 : A 19 3=3+L 18 3 := by
    have eqn := tr.even 18 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 18 3
    simp only [b3,b2,h183,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    omega
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have l194 : L 19 4=0 := by
    have eqn := tr.low 19 3 (by decide)
    have bit18 := tr.low_bound 18 3
    have bit19 := tr.low_bound 19 3
    simp only [c3,Nat.reduceAdd,Nat.reduceDiv] at eqn
    omega
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have d3 : A 20 3=(3+L 18 3+L 19 3)%10+(3+L 18 3)%10 := by
    simpa only [c3,h194,Nat.add_zero] using tr.odd 19 (by decide) 3 (by decide)
  have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have l204 : L 20 4=(A 20 3+L 20 3)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 20 3 (by decide)
  have penult : A 21 4=(10+(A 20 3+L 20 3)/10)%10+(A 20 3+1)%10 := by
    simpa only [d4,l204,h204] using tr.even 20 (by decide) 4 (by decide) (by decide)
  exact penult_arithmetic (L 18 3) (L 19 3) (L 20 3) (A 20 3) (A 21 4)
    (tr.low_bound 18 3) (tr.low_bound 19 3) (tr.low_bound 20 3) d3 penult

/-- The SAME actual returning cap cannot have phase17 last4 [14,6,5,5]. -/
theorem returning_phase_seventeen_fourteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=14)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) : False := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have b2 := (cap 17 2 (by decide)).trans a2
  have b3 := (cap 17 3 (by decide)).trans a3
  have b4 := (cap 17 4 (by decide)).trans a4
  have b5 := (cap 17 5 (by decide)).trans a5
  have lowCases : tailLow k R 17 2=0 ∨ tailLow k R 17 2=1 := by
    have bit := tr.low_bound 17 2
    omega
  rcases lowCases with zero | one
  · exact existingSeventeenFourteenForbidden
      (tailCell k R) (tailLow k R) (tailHigh k R) tr b3 b4 b5
      (Or.inr ⟨b2,zero⟩)
  · have forbidden := trace_fourteen_penult
      (tailCell k R) (tailLow k R) (tailHigh k R) tr b2 one b3 b4 b5
    have lastTail := existingSeventeenFourteenTerminal
      (tailCell k R) (tailLow k R) (tailHigh k R) tr b2 one b3 b4 b5
    have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 :=
      (cap 21 5 (by decide)).symm.trans lastTail
    have permitted := (returning_phase_twenty_one_last_five_residual k R hk h hw last).1
    have forbiddenCap :
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=0 ∨
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=1 ∨
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=7 ∨
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=8 ∨
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=9 := by
      simpa only [cap 21 4 (by decide)] using forbidden
    omega

theorem returning_phase_seventeen_fourth_not_fourteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≠14 := by
  intro a2
  exact returning_phase_seventeen_fourteen_impossible k R hk h hw a2 a3 a4 a5

#print axioms returning_phase_seventeen_fourteen_impossible
#print axioms returning_phase_seventeen_fourth_not_fourteen
end NeutralNineCap.EightBulkSeventeenFourteenExclusion

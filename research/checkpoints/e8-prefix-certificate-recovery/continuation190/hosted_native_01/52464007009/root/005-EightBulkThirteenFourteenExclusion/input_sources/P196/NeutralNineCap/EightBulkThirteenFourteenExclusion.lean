import P196.NeutralNineCap.EightBulkSeventeenFourteenExclusion

/-! Actual phase13 sixth14 exclusion, preserving last5 [15,3,7,7,5].
The original crop15 forces the actual phase16 sixth<=8 and fifth9;
the actual even16 edge therefore gives phase17 last4 [14,6,5,5].
The phase17 obstruction finishes on the same return.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenFourteenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkSeventeenFourteenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem trace_fourteen_to_seventeen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a0 : A 13 0=14) (a1 : A 13 1=15) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    : A 17 2=14 ∧ A 17 3=6 ∧ A 17 4=5 ∧ A 17 5=5 := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by simpa [a5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by simpa [a4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by simpa [a3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by simpa [a2,h133] using tr.high 13 2 (by decide)
  have h131 : H 13 1=1 := by simpa [a1,h132] using tr.high 13 1 (by decide)
  have l131 : L 13 1=1 := by
    have eqn := tr.low 13 0 (by decide)
    have bit := tr.low_bound 13 0
    simp only [a0,Nat.reduceAdd,Nat.reduceDiv] at eqn
    omega
  have l132 : L 13 2=1 := by simpa [a1,l131] using tr.low 13 1 (by decide)
  have l133 : L 13 3=0 := by simpa [a2,l132] using tr.low 13 2 (by decide)
  have l134 : L 13 4=0 := by simpa [a3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by simpa [a4,l134] using tr.low 13 4 (by decide)
  have b0 : A 14 0=9+L 13 0 := by
    have eqn := tr.odd 13 (by decide) 0 (by decide)
    have bit := tr.low_bound 13 0
    simp only [a0,h131,Nat.reduceAdd,Nat.reduceMod] at eqn
    omega
  have b1 : A 14 1=11 := by simpa [a1,l131,h132] using tr.odd 13 (by decide) 1 (by decide)
  have b2 : A 14 2=7 := by simpa [a2,l132,h133] using tr.odd 13 (by decide) 2 (by decide)
  have b3 : A 14 3=14 := by simpa [a3,l133,h134] using tr.odd 13 (by decide) 3 (by decide)
  have b4 : A 14 4=14 := by simpa [a4,l134,h135] using tr.odd 13 (by decide) 4 (by decide)
  have b5 : A 14 5=10 := by simpa [a5,l135,h136] using tr.odd 13 (by decide) 5 (by decide)
  have h146 : H 14 6=0 := tr.high_end 14
  have h145 : H 14 5=1 := by simpa [b5,h146] using tr.high 14 5 (by decide)
  have h144 : H 14 4=1 := by simpa [b4,h145] using tr.high 14 4 (by decide)
  have h143 : H 14 3=1 := by simpa [b3,h144] using tr.high 14 3 (by decide)
  have h142 : H 14 2=0 := by simpa [b2,h143] using tr.high 14 2 (by decide)
  have h141 : H 14 1=1 := by simpa [b1,h142] using tr.high 14 1 (by decide)
  have l142 : L 14 2=1 := by
    have eqn := tr.low 14 1 (by decide)
    have bit := tr.low_bound 14 1
    simp only [b1,Nat.reduceAdd,Nat.reduceDiv] at eqn
    omega
  have l143 : L 14 3=0 := by simpa [b2,l142] using tr.low 14 2 (by decide)
  have l144 : L 14 4=1 := by simpa [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by simpa [b4,l144] using tr.low 14 4 (by decide)
  have c1 : A 15 1≤3 := by
    have eqn := tr.even 14 (by decide) 1 (by decide) (by decide)
    have bit13 := tr.low_bound 13 0
    have bit14 := tr.low_bound 14 1
    simp only [b1,b0,h141,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    omega
  have c2 : A 15 2=9 := by simpa [b2,l142,b1,h142] using tr.even 14 (by decide) 2 (by decide) (by decide)
  have c3 : A 15 3=12 := by simpa [b3,l143,b2,h143] using tr.even 14 (by decide) 3 (by decide) (by decide)
  have c4 : A 15 4=10 := by simpa [b4,l144,b3,h144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have c5 : A 15 5=6 := by simpa [b5,l145,b4,h145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  have h156 : H 15 6=0 := tr.high_end 15
  have h155 : H 15 5=0 := by simpa [c5,h156] using tr.high 15 5 (by decide)
  have h154 : H 15 4=1 := by simpa [c4,h155] using tr.high 15 4 (by decide)
  have h153 : H 15 3=1 := by simpa [c3,h154] using tr.high 15 3 (by decide)
  have h152 : H 15 2=1 := by simpa [c2,h153] using tr.high 15 2 (by decide)
  have l152 : L 15 2=0 := by
    have eqn := tr.low 15 1 (by decide)
    have bit := tr.low_bound 15 1
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l153 : L 15 3=0 := by simpa [c2,l152] using tr.low 15 2 (by decide)
  have l154 : L 15 4=1 := by simpa [c3,l153] using tr.low 15 3 (by decide)
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d0 : A 16 0≤8 := by
    have eqn := tr.crop15 0 (by decide)
    have bit := tr.low_bound 15 1
    simp only [h152,Nat.reduceAdd,Nat.reduceMod] at eqn
    omega
  have d1 : A 16 1=9 := by simpa [c2,l152,h153] using tr.crop15 1 (by decide)
  have d2 : A 16 2=5 := by simpa [c3,l153,h154] using tr.crop15 2 (by decide)
  have d3 : A 16 3=1 := by simpa [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by simpa [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by simpa [l156] using tr.pad15
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by simpa [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by simpa [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by simpa [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by simpa [d2,h163] using tr.high 16 2 (by decide)
  have l161 : L 16 1=0 := by
    have eqn := tr.low 16 0 (by decide)
    have bit0 := tr.low_bound 16 0
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l162 : L 16 2=0 := by simpa [d1,l161] using tr.low 16 1 (by decide)
  have l163 : L 16 3=0 := by simpa [d2,l162] using tr.low 16 2 (by decide)
  have l164 : L 16 4=0 := by simpa [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by simpa [d4,l164] using tr.low 16 4 (by decide)
  have e2 : A 17 2=14 := by simpa [d2,l162,d1,h162] using tr.even 16 (by decide) 2 (by decide) (by decide)
  have e3 : A 17 3=6 := by simpa [d3,l163,d2,h163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have e4 : A 17 4=5 := by simpa [d4,l164,d3,h164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by simpa [d5,l165,d4,h165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  exact ⟨e2,e3,e4,e5⟩

/-- The entire X14 branch is excluded without an incoming-low premise. -/
theorem returning_phase_thirteen_fourteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (h0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=14) : False := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have out := trace_fourteen_to_seventeen
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 0 (by decide)).trans h0) ((cap 13 1 (by decide)).trans h1)
    ((cap 13 2 (by decide)).trans h2) ((cap 13 3 (by decide)).trans h3)
    ((cap 13 4 (by decide)).trans h4) ((cap 13 5 (by decide)).trans h5)
  rcases out with ⟨a2,a3,a4,a5⟩
  exact returning_phase_seventeen_fourteen_impossible k R hk h hw
    ((cap 17 2 (by decide)).symm.trans a2) ((cap 17 3 (by decide)).symm.trans a3)
    ((cap 17 4 (by decide)).symm.trans a4) ((cap 17 5 (by decide)).symm.trans a5)

theorem returning_phase_thirteen_sixth_not_fourteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6≠14 := by
  intro h0
  exact returning_phase_thirteen_fourteen_impossible k R hk h hw h1 h2 h3 h4 h5 h0

#print axioms returning_phase_thirteen_fourteen_impossible
#print axioms returning_phase_thirteen_sixth_not_fourteen
end NeutralNineCap.EightBulkThirteenFourteenExclusion

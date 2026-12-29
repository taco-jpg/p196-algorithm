import P196.NeutralNineCap.EightBulkSeventeenFourteenExclusion
import P196.NeutralNineCap.EightBulkSeventeenSixSevenExclusion

/-! Original phase13 upper-sixth C12 profile. The real crop15 carry is
retained until its two alternatives are checked. The same actual return
then forces crop15 carry0, phase16 fifth incoming1, and phase17 last4
[15,6,5,5]. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenUpperProfile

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
open NeutralNineCap.EightBulkSeventeenSixSevenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem trace_upper_crop_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a1 : A 13 1=15) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    (l131 : L 13 1=1) :
    (L 15 2=0 ∧ A 16 1=9 ∧ A 16 2=5 ∧ L 16 2=L 16 1 ∧
      A 17 2=14+L 16 1 ∧ A 17 3=6 ∧ A 17 4=5 ∧ A 17 5=5) ∨
    (L 15 2=1 ∧ A 17 2=6 ∧ A 17 3=7 ∧ A 17 4=5 ∧ A 17 5=5) := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by simpa [a5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by simpa [a4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by simpa [a3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by simpa [a2,h133] using tr.high 13 2 (by decide)
  have h131 : H 13 1=1 := by simpa [a1,h132] using tr.high 13 1 (by decide)
  have l132 : L 13 2=1 := by simpa [a1,l131] using tr.low 13 1 (by decide)
  have l133 : L 13 3=0 := by simpa [a2,l132] using tr.low 13 2 (by decide)
  have l134 : L 13 4=0 := by simpa [a3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by simpa [a4,l134] using tr.low 13 4 (by decide)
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
  have c2 : A 15 2=9 := by simpa [b2,l142,b1,h142] using tr.even 14 (by decide) 2 (by decide) (by decide)
  have c3 : A 15 3=12 := by simpa [b3,l143,b2,h143] using tr.even 14 (by decide) 3 (by decide) (by decide)
  have c4 : A 15 4=10 := by simpa [b4,l144,b3,h144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have c5 : A 15 5=6 := by simpa [b5,l145,b4,h145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  have h156 : H 15 6=0 := tr.high_end 15
  have h155 : H 15 5=0 := by simpa [c5,h156] using tr.high 15 5 (by decide)
  have h154 : H 15 4=1 := by simpa [c4,h155] using tr.high 15 4 (by decide)
  have h153 : H 15 3=1 := by simpa [c3,h154] using tr.high 15 3 (by decide)
  have h152 : H 15 2=1 := by simpa [c2,h153] using tr.high 15 2 (by decide)
  have l153 : L 15 3=L 15 2 := by
    have eqn := tr.low 15 2 (by decide)
    have bit := tr.low_bound 15 2
    simp only [c2,Nat.reduceAdd] at eqn
    omega
  have l154 : L 15 4=1 := by
    have eqn := tr.low 15 3 (by decide)
    have bit := tr.low_bound 15 3
    simp only [c3,Nat.reduceAdd] at eqn
    omega
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d1 : A 16 1=(9+L 15 2)%10 := by
    simpa [c2,h153] using tr.crop15 1 (by decide)
  have d2 : A 16 2=5+L 15 2 := by
    have eqn := tr.crop15 2 (by decide)
    have bit := tr.low_bound 15 2
    simp only [c3,l153,h154,Nat.reduceAdd,Nat.reduceMod] at eqn
    omega
  have d3 : A 16 3=1 := by simpa [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by simpa [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by simpa [l156] using tr.pad15
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by simpa [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by simpa [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by simpa [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by
    have eqn := tr.high 16 2 (by decide)
    have bit := tr.low_bound 15 2
    simp only [d2,h163,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have l163 : L 16 3=0 := by
    have eqn := tr.low 16 2 (by decide)
    have bit15 := tr.low_bound 15 2
    have bit16 := tr.low_bound 16 2
    simp only [d2,Nat.reduceAdd] at eqn
    omega
  have l164 : L 16 4=0 := by simpa [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by simpa [d4,l164] using tr.low 16 4 (by decide)
  have e4 : A 17 4=5 := by simpa [d4,l164,d3,h164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by simpa [d5,l165,d4,h165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have cropCases : L 15 2=0 ∨ L 15 2=1 := by
    have bit := tr.low_bound 15 2
    omega
  rcases cropCases with zero | one
  · have d1zero : A 16 1=9 := by simpa [zero] using d1
    have d2zero : A 16 2=5 := by simpa [zero] using d2
    have l162 : L 16 2=L 16 1 := by
      have eqn := tr.low 16 1 (by decide)
      have bit := tr.low_bound 16 1
      simp only [d1zero,Nat.reduceAdd] at eqn
      omega
    have e2 : A 17 2=14+L 16 1 := by
      have eqn := tr.even 16 (by decide) 2 (by decide) (by decide)
      have bit := tr.low_bound 16 1
      simp only [d2zero,l162,d1zero,h162,Nat.reduceAdd,Nat.reduceSub,
        Nat.add_zero,Nat.reduceMod] at eqn
      omega
    have e3 : A 17 3=6 := by simpa [d3,l163,d2zero,h163] using tr.even 16 (by decide) 3 (by decide) (by decide)
    exact Or.inl ⟨zero,d1zero,d2zero,l162,e2,e3,e4,e5⟩
  · have d1one : A 16 1=0 := by simpa [one] using d1
    have d2one : A 16 2=6 := by simpa [one] using d2
    have l162 : L 16 2=0 := by
      have eqn := tr.low 16 1 (by decide)
      have bit := tr.low_bound 16 1
      simp only [d1one,Nat.reduceAdd,Nat.zero_add] at eqn
      omega
    have e2 : A 17 2=6 := by simpa [d2one,l162,d1one,h162] using tr.even 16 (by decide) 2 (by decide) (by decide)
    have e3 : A 17 3=7 := by simpa [d3,l163,d2one,h163] using tr.even 16 (by decide) 3 (by decide) (by decide)
    exact Or.inr ⟨one,e2,e3,e4,e5⟩

/-- The actual phase13 incoming-fifth carry1 forces a unique phase17 tail. -/
theorem returning_phase_thirteen_fifth_low_one_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (incoming : tailLow k R 13 1=1) :
    tailLow k R 15 2=0 ∧ tailLow k R 16 1=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=9 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 4=5 ∧
    tailLow k R 16 2=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=15 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have profile := trace_upper_crop_profile
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 1 (by decide)).trans h1) ((cap 13 2 (by decide)).trans h2)
    ((cap 13 3 (by decide)).trans h3) ((cap 13 4 (by decide)).trans h4)
    ((cap 13 5 (by decide)).trans h5) incoming
  rcases profile with zero | one
  · rcases zero with ⟨v0,d1,d2,l162,e2,e3,e4,e5⟩
    have f1 : tailLow k R 16 1=1 := by
      have bit := tr.low_bound 16 1
      have fCases : tailLow k R 16 1=0 ∨ tailLow k R 16 1=1 := by omega
      rcases fCases with f0 | f1
      · have a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=14 := by
          have e2zero : tailCell k R 17 2=14 := by simpa [f0] using e2
          exact (cap 17 2 (by decide)).symm.trans e2zero
        exact False.elim (returning_phase_seventeen_fourteen_impossible k R hk h hw
          a2 ((cap 17 3 (by decide)).symm.trans e3)
          ((cap 17 4 (by decide)).symm.trans e4)
          ((cap 17 5 (by decide)).symm.trans e5))
      · exact f1
    have a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=15 := by
      have e2one : tailCell k R 17 2=15 := by simpa [f1] using e2
      exact (cap 17 2 (by decide)).symm.trans e2one
    exact ⟨v0,f1,(cap 16 1 (by decide)).symm.trans d1,
      (cap 16 2 (by decide)).symm.trans d2,l162.trans f1,a2,
      (cap 17 3 (by decide)).symm.trans e3,
      (cap 17 4 (by decide)).symm.trans e4,
      (cap 17 5 (by decide)).symm.trans e5⟩
  · rcases one with ⟨_,e2,e3,e4,e5⟩
    exact False.elim (returning_phase_seventeen_six_seven_impossible k R hk h hw
      ((cap 17 2 (by decide)).symm.trans e2)
      ((cap 17 3 (by decide)).symm.trans e3)
      ((cap 17 4 (by decide)).symm.trans e4)
      ((cap 17 5 (by decide)).symm.trans e5))

/-- The original upper-sixth condition supplies the carry, rather than assuming it. -/
theorem returning_phase_thirteen_upper_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6) :
    tailLow k R 15 2=0 ∧ tailLow k R 16 1=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=9 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 4=5 ∧
    tailLow k R 16 2=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=15 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cellLower : 10≤tailCell k R 13 0 := by
    simpa only [actual_tail_cap k R hw 13 0 (by decide)] using lower
  have incoming : tailLow k R 13 1=1 := by
    have eqn := tr.low 13 0 (by decide)
    have bit := tr.low_bound 13 1
    simp only [Nat.reduceAdd] at eqn
    omega
  exact returning_phase_thirteen_fifth_low_one_profile
    k R hk h hw h1 h2 h3 h4 h5 incoming

#print axioms returning_phase_thirteen_fifth_low_one_profile
#print axioms returning_phase_thirteen_upper_profile
end NeutralNineCap.EightBulkThirteenUpperProfile

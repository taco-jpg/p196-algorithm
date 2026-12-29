import P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement

/-! Actual forward crop15 at its leftmost retained cell fixes the X9
phase17 suffix and selects the terminal-five branch. One trace is used
throughout. This is a necessary profile, not a cap occurrence claim.
SOURCE_ONLY_UNCOMPILED; strict compilation, official object replay and
the permitted imported axiom audit remain outstanding. -/
namespace NeutralNineCap.EightBulkTwelveNineForwardRefinement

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

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The leftmost actual crop cell supplies the new phase16 low constraint. -/
theorem trace_nine_forward_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a0 : A 13 0=9) (a1 : A 13 1=15) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    (l130 : L 13 0=1) :
    A 16 0=5+L 15 1 ∧ A 16 1=9 ∧ L 16 1=0 ∧
    A 17 1=14+L 15 1 ∧ A 17 2=14 ∧ L 17 2=1 ∧
    A 17 3=6 ∧ A 17 4=5 ∧ A 17 5=5 := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by simpa [a5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by simpa [a4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by simpa [a3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by simpa [a2,h133] using tr.high 13 2 (by decide)
  have h131 : H 13 1=1 := by simpa [a1,h132] using tr.high 13 1 (by decide)
  have l131 : L 13 1=1 := by simpa [a0,l130] using tr.low 13 0 (by decide)
  have l132 : L 13 2=1 := by simpa [a1,l131] using tr.low 13 1 (by decide)
  have l133 : L 13 3=0 := by simpa [a2,l132] using tr.low 13 2 (by decide)
  have l134 : L 13 4=0 := by simpa [a3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by simpa [a4,l134] using tr.low 13 4 (by decide)
  have b0 : A 14 0=0 := by simpa [a0,l130,h131] using tr.odd 13 (by decide) 0 (by decide)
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
  have l141 : L 14 1=0 := by
    have eqn := tr.low 14 0 (by decide)
    have bit := tr.low_bound 14 0
    rw [b0] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l142 : L 14 2=1 := by simpa [b1,l141] using tr.low 14 1 (by decide)
  have l143 : L 14 3=0 := by simpa [b2,l142] using tr.low 14 2 (by decide)
  have l144 : L 14 4=1 := by simpa [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by simpa [b4,l144] using tr.low 14 4 (by decide)
  have c1 : A 15 1=2 := by simpa [b1,l141,b0,h141] using tr.even 14 (by decide) 1 (by decide) (by decide)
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
    rw [c1] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l153 : L 15 3=0 := by simpa [c2,l152] using tr.low 15 2 (by decide)
  have l154 : L 15 4=1 := by simpa [c3,l153] using tr.low 15 3 (by decide)
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d0 : A 16 0=5+L 15 1 := by
    have eqn := tr.crop15 0 (by decide)
    have bit := tr.low_bound 15 1
    simp only [c1,h152] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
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
  have h161 : H 16 1=0 := by simpa [d1,h162] using tr.high 16 1 (by decide)
  have l161 : L 16 1=0 := by
    have eqn := tr.low 16 0 (by decide)
    have bit0 := tr.low_bound 16 0
    have bit15 := tr.low_bound 15 1
    rw [d0] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l162 : L 16 2=0 := by simpa [d1,l161] using tr.low 16 1 (by decide)
  have l163 : L 16 3=0 := by simpa [d2,l162] using tr.low 16 2 (by decide)
  have l164 : L 16 4=0 := by simpa [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by simpa [d4,l164] using tr.low 16 4 (by decide)
  have e1 : A 17 1=14+L 15 1 := by
    have eqn := tr.even 16 (by decide) 1 (by decide) (by decide)
    have bit := tr.low_bound 15 1
    simp only [d1,l161,d0,h161] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have e2 : A 17 2=14 := by simpa [d2,l162,d1,h162] using tr.even 16 (by decide) 2 (by decide) (by decide)
  have e3 : A 17 3=6 := by simpa [d3,l163,d2,h163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have e4 : A 17 4=5 := by simpa [d4,l164,d3,h164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by simpa [d5,l165,d4,h165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have l172 : L 17 2=1 := by
    have eqn := tr.low 17 1 (by decide)
    have bit17 := tr.low_bound 17 1
    have bit15 := tr.low_bound 15 1
    rw [e1] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  exact ⟨d0,d1,l161,e1,e2,l172,e3,e4,e5⟩

private theorem trace_fourteen_low_one_terminal_five
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 17 2=14) (l172 : L 17 2=1)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5) :
    A 21 5=5 := by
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
    rw [b3] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c3 : A 19 3=3+L 18 3 := by
    have eqn := tr.even 18 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 18 3
    simp only [b3,b2,h183] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have l194 : L 19 4=0 := by
    have eqn := tr.low 19 3 (by decide)
    have bit18 := tr.low_bound 18 3
    have bit19 := tr.low_bound 19 3
    rw [c3] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have l205 : L 20 5=1 := by
    have eqn := tr.low 20 4 (by decide)
    have bit := tr.low_bound 20 4
    rw [d4] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at eqn
    omega
  simpa [d5,l205,d4,h205] using tr.even 20 (by decide) 5 (by decide) (by decide)

/-- X9 uses the pending provider's actual phase13 low-carry restriction. -/
theorem returning_phase_thirteen_nine_forward_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : EightBulkLateTerminalBoundary.capCell k R 13 6=9) (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3) (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7) (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    EightBulkLateTerminalBoundary.capCell k R 16 6=5+tailLow k R 15 1 ∧
    EightBulkLateTerminalBoundary.capCell k R 16 5=9 ∧ tailLow k R 16 1=0 ∧
    EightBulkLateTerminalBoundary.capCell k R 17 5=14+tailLow k R 15 1 ∧
    EightBulkLateTerminalBoundary.capCell k R 17 4=14 ∧ tailLow k R 17 2=1 ∧
    EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧ EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧ EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have profile := returning_phase_thirteen_twelve_eight_nine_late_profile
    k R hk h hw (Or.inr h0) h1 h2 h3 h4 h5
  have inlet : tailLow k R 13 0=1 := by
    rcases profile with hh | hh
    · have hx := hh.1
      omega
    · exact hh.2
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have out := trace_nine_forward_profile
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw)
    ((cap 13 0 (by decide)).trans h0) ((cap 13 1 (by decide)).trans h1)
    ((cap 13 2 (by decide)).trans h2) ((cap 13 3 (by decide)).trans h3)
    ((cap 13 4 (by decide)).trans h4) ((cap 13 5 (by decide)).trans h5) inlet
  simpa only [cap 16 0 (by decide),cap 16 1 (by decide),
    cap 17 1 (by decide),cap 17 2 (by decide),cap 17 3 (by decide),
    cap 17 4 (by decide),cap 17 5 (by decide)] using out

/-- X9 selects the terminal-five branch of the existing actual classification. -/
theorem returning_phase_thirteen_nine_terminal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : EightBulkLateTerminalBoundary.capCell k R 13 6=9) (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3) (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7) (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    EightBulkLateTerminalBoundary.capCell k R 21 1=5 ∧ tailLow k R 21 5=0 ∧
    EightBulkLateTerminalBoundary.capCell k R 22 1=10 ∧ EightBulkLateTerminalBoundary.capCell k R 23 1=2 ∧
    tailLow k R 23 5=0 ∧ EightBulkLateTerminalBoundary.capCell k R 24 1=4 ∧ EightBulkLateTerminalBoundary.capCell k R 21 2≤8 := by
  have forward := returning_phase_thirteen_nine_forward_profile
    k R hk h hw h0 h1 h2 h3 h4 h5
  rcases forward with ⟨_,_,_,_,a2,l172,a3,a4,a5⟩
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have last := trace_fourteen_low_one_terminal_five
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 17 2 (by decide)).trans a2) l172
    ((cap 17 3 (by decide)).trans a3) ((cap 17 4 (by decide)).trans a4)
    ((cap 17 5 (by decide)).trans a5)
  have five : EightBulkLateTerminalBoundary.capCell k R 21 1=5 := by
    simpa only [cap 21 5 (by decide)] using last
  have remainder :
      tailLow k R 21 5=0 ∧ tailCell k R 22 5=10 ∧
      tailCell k R 23 5=2 ∧ tailLow k R 23 5=0 ∧ tailCell k R 24 5=4 := by
    rcases tail_terminal_classification (tailCell k R) (tailLow k R)
      (tailHigh k R) tr with hh | hh | hh | hh
    · have hx := hh.1
      omega
    · have hx := hh.1
      omega
    · exact hh.2
    · have hx := hh.1
      omega
  have bound := returning_phase_twenty_one_last_five_penult_le_eight
    k R hk h hw five
  rcases remainder with ⟨l21,a22,a23,l23,a24⟩
  refine ⟨five,l21,?_,?_,l23,?_,bound⟩
  · simpa only [cap 22 5 (by decide)] using a22
  · simpa only [cap 23 5 (by decide)] using a23
  · simpa only [cap 24 5 (by decide)] using a24

#print axioms trace_nine_forward_profile
#print axioms returning_phase_thirteen_nine_forward_profile
#print axioms returning_phase_thirteen_nine_terminal_profile
end NeutralNineCap.EightBulkTwelveNineForwardRefinement

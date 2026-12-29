import P196.NeutralNineCap.EightBulkTwelveNineForwardRefinement

/-! Actual X8 carry refinement on one positive returning trace.
The phase13 six-cell suffix is [8,15,3,7,7,5]. The existing C12 profile,
existing terminal-five supplier and terminal classification are reused.
All entering lows remain their original actual scans.

SOURCE_ONLY_UNCOMPILED. No X8 exclusion or P196 verdict is asserted.
-/
namespace NeutralNineCap.EightBulkTwelveEightForwardRefinement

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

macro "existingX8TerminalFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveNineForwardRefinement
    `NeutralNineCap.EightBulkTwelveNineForwardRefinement.trace_fourteen_low_one_terminal_five))

private theorem early_arithmetic
    (l q n m d f B s : Nat)
    (hl : l≤1) (hq : q≤1) (hn : n≤1) (hm : m≤1)
    (inlet : l=0 → q=1)
    (hd : d=(9+l+q)%10+(9+l)%10)
    (hf : f=(d+n)/10)
    (hB : B=(18+f)%10+(d+1)%10)
    (scan : (B+m)/10=1)
    (hs : s=(B+m)%10+(B+1)%10) :
    s≤2 := by
  have lc : l=0 ∨ l=1 := by omega
  have qc : q=0 ∨ q=1 := by omega
  have nc : n=0 ∨ n=1 := by omega
  have mc : m=0 ∨ m=1 := by omega
  rcases lc with rfl | rfl
  all_goals rcases qc with rfl | rfl
  all_goals rcases nc with rfl | rfl
  all_goals rcases mc with rfl | rfl
  all_goals simp_all

private theorem trace_eight_early
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a0 : A 13 0=8) (a1 : A 13 1=15) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    (d1 : A 16 1=18) (e2 : A 17 2=14) (l172 : L 17 2=1)
    (inlet : L 13 0=0 → L 15 1=1) :
    A 18 1≤2 ∧ A 17 3=6 ∧ A 17 4=5 ∧ A 17 5=5 := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by simpa [a5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by simpa [a4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by simpa [a3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by simpa [a2,h133] using tr.high 13 2 (by decide)
  have h131 : H 13 1=1 := by simpa [a1,h132] using tr.high 13 1 (by decide)
  have l131 : L 13 1=0 := by
    have eqn := tr.low 13 0 (by decide)
    have bit := tr.low_bound 13 0
    rw [a0] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l132 : L 13 2=1 := by simpa [a1,l131] using tr.low 13 1 (by decide)
  have l133 : L 13 3=0 := by simpa [a2,l132] using tr.low 13 2 (by decide)
  have l134 : L 13 4=0 := by simpa [a3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by simpa [a4,l134] using tr.low 13 4 (by decide)
  have b0 : A 14 0=17+L 13 0 := by
    have eqn := tr.odd 13 (by decide) 0 (by decide)
    have bit := tr.low_bound 13 0
    rw [a0,h131] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have b1 : A 14 1=10 := by simpa [a1,l131,h132] using tr.odd 13 (by decide) 1 (by decide)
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
  have l141 : L 14 1=1 := by
    have eqn := tr.low 14 0 (by decide)
    have bit0 := tr.low_bound 14 0
    have bit13 := tr.low_bound 13 0
    rw [b0] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l142 : L 14 2=1 := by simpa [b1,l141] using tr.low 14 1 (by decide)
  have l143 : L 14 3=0 := by simpa [b2,l142] using tr.low 14 2 (by decide)
  have l144 : L 14 4=1 := by simpa [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by simpa [b4,l144] using tr.low 14 4 (by decide)
  have c1 : A 15 1=9+L 13 0 := by
    have eqn := tr.even 14 (by decide) 1 (by decide) (by decide)
    have bit := tr.low_bound 13 0
    simp only [b1,l141,b0,h141] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have c2 : A 15 2=8 := by simpa [b2,l142,b1,h142] using tr.even 14 (by decide) 2 (by decide) (by decide)
  have c3 : A 15 3=12 := by simpa [b3,l143,b2,h143] using tr.even 14 (by decide) 3 (by decide) (by decide)
  have c4 : A 15 4=10 := by simpa [b4,l144,b3,h144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have c5 : A 15 5=6 := by simpa [b5,l145,b4,h145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  have h156 : H 15 6=0 := tr.high_end 15
  have h155 : H 15 5=0 := by simpa [c5,h156] using tr.high 15 5 (by decide)
  have h154 : H 15 4=1 := by simpa [c4,h155] using tr.high 15 4 (by decide)
  have h153 : H 15 3=1 := by simpa [c3,h154] using tr.high 15 3 (by decide)
  have h152 : H 15 2=0 := by simpa [c2,h153] using tr.high 15 2 (by decide)
  have l153 : L 15 3=0 := by
    have eqn := tr.low 15 2 (by decide)
    have bit := tr.low_bound 15 2
    rw [c2] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l154 : L 15 4=1 := by simpa [c3,l153] using tr.low 15 3 (by decide)
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d0 : A 16 0=(9+L 13 0+L 15 1)%10+(9+L 13 0)%10 := by
    simpa only [c1,h152,Nat.add_zero] using tr.crop15 0 (by decide)
  have d2 : A 16 2=5 := by simpa [c3,l153,h154] using tr.crop15 2 (by decide)
  have d3 : A 16 3=1 := by simpa [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by simpa [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by simpa [l156] using tr.pad15
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by simpa [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by simpa [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by simpa [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by simpa [d2,h163] using tr.high 16 2 (by decide)
  have h161 : H 16 1=1 := by simpa [d1,h162] using tr.high 16 1 (by decide)
  have l163 : L 16 3=0 := by
    have eqn := tr.low 16 2 (by decide)
    have bit := tr.low_bound 16 2
    rw [d2] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l164 : L 16 4=0 := by simpa [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by simpa [d4,l164] using tr.low 16 4 (by decide)
  have e1 : A 17 1=(18+L 16 1)%10+(A 16 0+1)%10 := by
    simpa only [d1,h161] using tr.even 16 (by decide) 1 (by decide) (by decide)
  have e3 : A 17 3=6 := by simpa [d3,l163,d2,h163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have e4 : A 17 4=5 := by simpa [d4,l164,d3,h164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by simpa [d5,l165,d4,h165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [e5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [e4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [e3,h174] using tr.high 17 3 (by decide)
  have h172 : H 17 2=1 := by simpa [e2,h173] using tr.high 17 2 (by decide)
  have step : A 18 1=(A 17 1+L 17 1)%10+(A 17 1+1)%10 := by
    simpa only [h172] using tr.odd 17 (by decide) 1 (by decide)
  have scan : (A 17 1+L 17 1)/10=1 := by
    have eqn := tr.low 17 1 (by decide)
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have out := early_arithmetic
    (L 13 0) (L 15 1) (L 16 0) (L 17 1)
    (A 16 0) (L 16 1) (A 17 1) (A 18 1)
    (tr.low_bound 13 0) (tr.low_bound 15 1)
    (tr.low_bound 16 0) (tr.low_bound 17 1)
    inlet d0 (tr.low 16 0 (by decide)) e1 scan step
  exact ⟨out,e3,e4,e5⟩

private theorem trace_eight_terminal_pair
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (hs : A 18 1≤2)
    (a2 : A 17 2=14) (l172 : L 17 2=1)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5) :
    A 21 4=8 ∧ A 21 5=5 := by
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
  have h182 : H 18 2=1 := by simpa [b2,h183] using tr.high 18 2 (by decide)
  have l182 : L 18 2=0 := by
    have eqn := tr.low 18 1 (by decide)
    have bit := tr.low_bound 18 1
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l183 : L 18 3=0 := by simpa [b2,l182] using tr.low 18 2 (by decide)
  have l184 : L 18 4=1 := by simpa [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c2 : A 19 2=10+A 18 1 := by
    have eqn := tr.even 18 (by decide) 2 (by decide) (by decide)
    simp only [b2,l182,h182] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have c3 : A 19 3=3 := by simpa [b3,l183,b2,h183] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have h193 : H 19 3=0 := by simpa [c3,h194] using tr.high 19 3 (by decide)
  have l193 : L 19 3=1 := by
    have eqn := tr.low 19 2 (by decide)
    have bit := tr.low_bound 19 2
    rw [c2] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l194 : L 19 4=0 := by simpa [c3,l193] using tr.low 19 3 (by decide)
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have d2 : A 20 2=2*A 18 1+L 19 2 := by
    have eqn := tr.odd 19 (by decide) 2 (by decide)
    have bit := tr.low_bound 19 2
    simp only [c2,h193,Nat.add_zero] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have d3 : A 20 3=7 := by simpa [c3,l193,h194] using tr.odd 19 (by decide) 3 (by decide)
  have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have l203 : L 20 3=0 := by
    have eqn := tr.low 20 2 (by decide)
    have bit19 := tr.low_bound 19 2
    have bit20 := tr.low_bound 20 2
    rw [d2] at eqn
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at eqn
    omega
  have l204 : L 20 4=0 := by simpa [d3,l203] using tr.low 20 3 (by decide)
  have e4 : A 21 4=8 := by simpa [d4,l204,d3,h204] using tr.even 20 (by decide) 4 (by decide) (by decide)
  have e5 : A 21 5=5 := existingX8TerminalFive A L H tr a2 l172 a3 a4 a5
  exact ⟨e4,e5⟩

/-- X8 forces the actual phase21 last two cap cells to be [8,5]. -/
theorem returning_phase_thirteen_eight_terminal_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=8) (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3) (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7) (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=8 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 := by
  have late := returning_phase_thirteen_twelve_eight_nine_late_profile
    k R hk h hw (Or.inl h0) h1 h2 h3 h4 h5
  have chosen : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=18 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=14 ∧
      tailLow k R 17 2=1 ∧
      (tailLow k R 13 0=0 → tailLow k R 15 1=1) := by
    rcases late with hh | hh
    · exact hh.2
    · have hx := hh.1
      omega
  rcases chosen with ⟨d1,e2,l172,inlet⟩
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have early := trace_eight_early
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 0 (by decide)).trans h0) ((cap 13 1 (by decide)).trans h1)
    ((cap 13 2 (by decide)).trans h2) ((cap 13 3 (by decide)).trans h3)
    ((cap 13 4 (by decide)).trans h4) ((cap 13 5 (by decide)).trans h5)
    ((cap 16 1 (by decide)).trans d1) ((cap 17 2 (by decide)).trans e2)
    l172 inlet
  rcases early with ⟨small,e3,e4,e5⟩
  have out := trace_eight_terminal_pair
    (tailCell k R) (tailLow k R) (tailHigh k R) tr small
    ((cap 17 2 (by decide)).trans e2) l172 e3 e4 e5
  simpa only [cap 21 4 (by decide),cap 21 5 (by decide)] using out

#print axioms returning_phase_thirteen_eight_terminal_pair
end NeutralNineCap.EightBulkTwelveEightForwardRefinement

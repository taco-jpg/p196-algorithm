import P196.NeutralNineCap.EightBulkThirteenUpperTerminalProfile
import P196.NeutralNineCap.EightBulkTwelveNineExclusion

/-! Actual X13 transport to phase25. The original upper C12 profile,
the accepted even18 leftward obstruction, and a genuine even24 interior
edge force phase25 penultimate at least8 with last5.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenThirteenLatePair

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkThirteenUpperProfile
open NeutralNineCap.EightBulkThirteenUpperTerminalProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingX13EvenEighteenObstruction" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveNineExclusion
    `NeutralNineCap.EightBulkTwelveNineExclusion.actual_even_eighteen_boundary_contradiction))

private theorem trace_thirteen_sixth_at_sixteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a0 : A 13 0=13) (a1 : A 13 1=15) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    (l152 : L 15 2=0) :
    A 16 0=9 ∧ A 16 3=1 ∧ A 16 4=13 ∧ A 16 5=10 := by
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
  have b0 : A 14 0=7+L 13 0 := by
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
  have l141 : L 14 1=0 := by
    have eqn := tr.low 14 0 (by decide)
    have bit13 := tr.low_bound 13 0
    have bit14 := tr.low_bound 14 0
    simp only [b0,Nat.reduceAdd] at eqn
    omega
  have l142 : L 14 2=1 := by
    have eqn := tr.low 14 1 (by decide)
    have bit := tr.low_bound 14 1
    simp only [b1,Nat.reduceAdd,Nat.reduceDiv] at eqn
    omega
  have l143 : L 14 3=0 := by simpa [b2,l142] using tr.low 14 2 (by decide)
  have l144 : L 14 4=1 := by simpa [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by simpa [b4,l144] using tr.low 14 4 (by decide)
  have c1 : A 15 1=9+L 13 0 := by
    have eqn := tr.even 14 (by decide) 1 (by decide) (by decide)
    have bit13 := tr.low_bound 13 0
    simp only [b1,l141,b0,h141,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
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
  have forced : L 13 0=0 ∧ L 15 1=0 := by
    have eqn := tr.low 15 1 (by decide)
    simp only [Nat.reduceAdd,c1,l152] at eqn
    omega
  have c1nine : A 15 1=9 := by simpa [forced.1] using c1
  have d0 : A 16 0=9 := by
    simpa [c1nine,forced.2,h152] using tr.crop15 0 (by decide)
  have l153 : L 15 3=0 := by simpa [c2,l152] using tr.low 15 2 (by decide)
  have l154 : L 15 4=1 := by simpa [c3,l153] using tr.low 15 3 (by decide)
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d3 : A 16 3=1 := by simpa [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by simpa [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by simpa [l156] using tr.pad15
  exact ⟨d0,d3,d4,d5⟩

private theorem trace_sixteen_nine_late_core
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (d0 : A 16 0=9) (d1 : A 16 1=9) (d2 : A 16 2=5)
    (d3 : A 16 3=1) (d4 : A 16 4=13) (d5 : A 16 5=10)
    (l161 : L 16 1=1)
    (a2 : A 17 2=15) (a3 : A 17 3=6)
    (a4 : A 17 4=5) (a5 : A 17 5=5) (l172 : L 17 2=0)
    (l193 : L 19 3=0)
    (last21 : A 21 5=5) (a214 : A 21 4=2) (l214 : L 21 4=0)
    (a234 : A 23 4=5) (l234 : L 23 4=0) :
    A 18 1=9 ∧ H 18 1=1 ∧ L 18 1=0 ∧ A 24 5=4 ∧
    (L 19 2=1 → 16≤A 24 3) := by
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by simpa [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by simpa [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by simpa [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by simpa [d2,h163] using tr.high 16 2 (by decide)
  have h161 : H 16 1=0 := by simpa [d1,h162] using tr.high 16 1 (by decide)
  have a1 : A 17 1=9 := by
    simpa [d1,l161,d0,h161] using tr.even 16 (by decide) 1 (by decide) (by decide)
  have l171 : L 17 1=0 := by
    have eqn := tr.low 17 1 (by decide)
    simp only [Nat.reduceAdd,a1,l172] at eqn
    omega
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have h172 : H 17 2=1 := by simpa [a2,h173] using tr.high 17 2 (by decide)
  have l173 : L 17 3=1 := by simpa [a2,l172] using tr.low 17 2 (by decide)
  have l174 : L 17 4=0 := by simpa [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b1 : A 18 1=9 := by simpa [a1,l171,h172] using tr.odd 17 (by decide) 1 (by decide)
  have b2 : A 18 2=10 := by simpa [a2,l172,h173] using tr.odd 17 (by decide) 2 (by decide)
  have b3 : A 18 3=13 := by simpa [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have h182 : H 18 2=1 := by simpa [b2,h183] using tr.high 18 2 (by decide)
  have h181 : H 18 1=1 := by simpa [b1,h182] using tr.high 18 1 (by decide)
  have l182 : L 18 2=L 18 1 := by
    have eqn := tr.low 18 1 (by decide)
    have bit := tr.low_bound 18 1
    simp only [Nat.reduceAdd,b1] at eqn
    omega
  have l183 : L 18 3=1 := by
    have eqn := tr.low 18 2 (by decide)
    have bit := tr.low_bound 18 2
    simp only [Nat.reduceAdd,b2] at eqn
    omega
  have l184 : L 18 4=1 := by simpa [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c2 : A 19 2=L 18 1 := by
    have eqn := tr.even 18 (by decide) 2 (by decide) (by decide)
    have bit := tr.low_bound 18 1
    simp only [Nat.reduceAdd,Nat.reduceSub,b2,l182,b1,h182,Nat.reduceMod] at eqn
    omega
  have c3 : A 19 3=5 := by simpa [b3,l183,b2,h183] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have h193 : H 19 3=0 := by simpa [c3,h194] using tr.high 19 3 (by decide)
  have l194 : L 19 4=0 := by simpa [c3,l193] using tr.low 19 3 (by decide)
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have s2 : A 20 2=2*L 18 1+L 19 2 := by
    have eqn := tr.odd 19 (by decide) 2 (by decide)
    have bit18 := tr.low_bound 18 1
    have bit19 := tr.low_bound 19 2
    simp only [Nat.reduceAdd,c2,h193,Nat.add_zero] at eqn
    omega
  have s3 : A 20 3=10 := by simpa [c3,l193,h194] using tr.odd 19 (by decide) 3 (by decide)
  have s4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have s5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [s5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [s4,h205] using tr.high 20 4 (by decide)
  have h203 : H 20 3=1 := by simpa [s3,h204] using tr.high 20 3 (by decide)
  have l203 : L 20 3=0 := by
    have eqn := tr.low 20 2 (by decide)
    have bit18 := tr.low_bound 18 1
    have bit19 := tr.low_bound 19 2
    have bit20 := tr.low_bound 20 2
    simp only [Nat.reduceAdd,s2] at eqn
    omega
  have e3 : A 21 3=1+2*L 18 1+L 19 2 := by
    have eqn := tr.even 20 (by decide) 3 (by decide) (by decide)
    have bit18 := tr.low_bound 18 1
    have bit19 := tr.low_bound 19 2
    simp only [Nat.reduceAdd,Nat.reduceSub,s3,l203,s2,h203,Nat.reduceMod] at eqn
    omega
  have terminal :
      L 21 5=0 ∧ A 22 5=10 ∧ A 23 5=2 ∧ L 23 5=0 ∧ A 24 5=4 := by
    have cls := tail_terminal_classification A L H tr
    rcases cls with h0 | h2 | h5 | h7
    · have bad : (5 : Nat)=0 := last21.symm.trans h0.1
      cases bad
    · have bad : (5 : Nat)=2 := last21.symm.trans h2.1
      cases bad
    · exact h5.2
    · have bad : (5 : Nat)=7 := last21.symm.trans h7.1
      cases bad
  rcases terminal with ⟨l215,f5,g5,l235,a245⟩
  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by simpa [last21,h216] using tr.high 21 5 (by decide)
  have h214 : H 21 4=0 := by simpa [a214,h215] using tr.high 21 4 (by decide)
  have f4 : A 22 4=4 := by simpa [a214,l214,h215] using tr.odd 21 (by decide) 4 (by decide)
  have f3 : A 22 3=2*A 21 3+L 21 3 := by
    have eqn := tr.odd 21 (by decide) 3 (by decide)
    have bit18 := tr.low_bound 18 1
    have bit19 := tr.low_bound 19 2
    have bit21 := tr.low_bound 21 3
    simp only [Nat.reduceAdd,h214,Nat.add_zero] at eqn
    omega
  have f3small : A 22 3<10 := by
    have bit18 := tr.low_bound 18 1
    have bit19 := tr.low_bound 19 2
    have bit21 := tr.low_bound 21 3
    omega
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=1 := by simpa [f5,h226] using tr.high 22 5 (by decide)
  have h224 : H 22 4=0 := by simpa [f4,h225] using tr.high 22 4 (by decide)
  have g3 : A 23 3=4+L 22 4+A 22 3 := by
    have eqn := tr.crop22 3 (by decide)
    have smallFirst : 4+L 22 4<10 := by
      have bit := tr.low_bound 22 4
      omega
    simp only [Nat.reduceAdd,f4,h224,Nat.add_zero,
      Nat.mod_eq_of_lt smallFirst,Nat.mod_eq_of_lt f3small] at eqn
    exact eqn
  have low23 : (A 23 3+L 23 3)/10=0 :=
    (tr.low 23 3 (by decide)).symm.trans l234
  have zero18 : L 18 1=0 := by omega
  refine ⟨b1,h181,zero18,a245,?_⟩
  intro one19
  have e3two : A 21 3=2 := by simpa [zero18,one19] using e3
  have f3four : A 22 3=4+L 21 3 := by simpa [e3two] using f3
  have large23 : 8≤A 23 3 := by omega
  have sumSmall : A 23 3+L 23 3<10 := by omega
  have cellSmall : A 23 3<10 := by omega
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by simpa [g5,h236] using tr.high 23 5 (by decide)
  have h234 : H 23 4=0 := by simpa [a234,h235] using tr.high 23 4 (by decide)
  have eqn := tr.odd 23 (by decide) 3 (by decide)
  simp only [Nat.reduceAdd,h234,Nat.add_zero,
    Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt cellSmall] at eqn
  omega

/-- The SAME original X13 branch has an actual phase25 penultimate at least8. -/
theorem returning_phase_thirteen_thirteen_late_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (h0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=13) :
    8≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6 := by omega
  have early := returning_phase_thirteen_upper_profile k R hk h hw h1 h2 h3 h4 h5 lower
  rcases early with ⟨v0,l161,a161,a162,l162,a172,a173,a174,a175⟩
  have terminal := returning_phase_thirteen_upper_terminal_two_profile
    k R hk h hw h1 h2 h3 h4 h5 lower
  rcases terminal with
    ⟨_,_,g0,m0,last21,penult21,low21,penult23,low23,penult24,last25,last26,low25⟩
  have sixteen := trace_thirteen_sixth_at_sixteen
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 0 (by decide)).trans h0) ((cap 13 1 (by decide)).trans h1)
    ((cap 13 2 (by decide)).trans h2) ((cap 13 3 (by decide)).trans h3)
    ((cap 13 4 (by decide)).trans h4) ((cap 13 5 (by decide)).trans h5) v0
  rcases sixteen with ⟨d0,d3,d4,d5⟩
  have core := trace_sixteen_nine_late_core
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    d0 ((cap 16 1 (by decide)).trans a161) ((cap 16 2 (by decide)).trans a162)
    d3 d4 d5 l161
    ((cap 17 2 (by decide)).trans a172) ((cap 17 3 (by decide)).trans a173)
    ((cap 17 4 (by decide)).trans a174) ((cap 17 5 (by decide)).trans a175)
    g0 m0 ((cap 21 5 (by decide)).trans last21)
    ((cap 21 4 (by decide)).trans penult21) low21
    ((cap 23 4 (by decide)).trans penult23) low23
  rcases core with ⟨a181,h181,l181,a245,large24⟩
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have one19 : tailLow k R 19 2=1 := by
    have bit := tr.low_bound 19 2
    have alternatives : tailLow k R 19 2=0 ∨ tailLow k R 19 2=1 := by omega
    rcases alternatives with zero | one
    · have inside (u : Nat) : j+1<(Q u).length := by rw [hlen]; omega
      have stop : lowAt (Q 19) (rightFrameAt 19).lowIn (j+1+1)=0 := by
        simpa only [Q,j,tailLow,Nat.add_assoc,Nat.reduceAdd] using zero
      exact False.elim (existingX13EvenEighteenObstruction
        (Q 18) (Q 19) (edge 18) (j+1) (inside 18) (inside 19)
        a181 l181 h181 stop)
    · exact one
  have lower24 : 16≤tailCell k R 24 3 := large24 one19
  have upper24 : tailCell k R 24 3≤18 :=
    existingPhaseElevenCellBound (Q 24) (edge 24).1 (j+3)
  have a244 : tailCell k R 24 4=10 := (cap 24 4 (by decide)).trans penult24
  have h246 : tailHigh k R 24 6=1 := tr.high_end 24
  have h245 : tailHigh k R 24 5=0 := by simpa [a245,h246] using tr.high 24 5 (by decide)
  have h244 : tailHigh k R 24 4=1 := by simpa [a244,h245] using tr.high 24 4 (by decide)
  have l244 : tailLow k R 24 4=1 := by
    have eqn := tr.low 24 3 (by decide)
    have bit := tr.low_bound 24 3
    simp only [Nat.reduceAdd] at eqn
    omega
  have crop : (rightFrameAt 24).targetLeft.length=0 := rfl
  have previous : j+4-1=j+3 := by omega
  have raw := right_cap_interior_step 24 (j+4) (Q 24) (Q 25)
    (edge 24) (by dsimp only [j]; omega)
    (by rw [hlen]; omega)
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero,hlen]; omega)
  have actual :
      cell (Q 25) (j+4)=
      (cell (Q 24) (j+4)+lowAt (Q 24) (rightFrameAt 24).lowIn (j+4))%10+
      (cell (Q 24) (j+3)+highAt (Q 24) (rightFrameAt 24).highIn (j+4))%10 := by
    simpa only [cell,crop,Nat.sub_zero,Nat.reduceMod,ite_true,previous] using raw
  have step24 :
      tailCell k R 25 4=
      (tailCell k R 24 4+tailLow k R 24 4)%10+
      (tailCell k R 24 3+tailHigh k R 24 4)%10 := by
    simpa only [tailCell,tailLow,tailHigh,Q,j] using actual
  have lower25 : 8≤tailCell k R 25 4 := by
    simp only [a244,l244,h244,Nat.reduceAdd,Nat.reduceMod] at step24
    omega
  exact ⟨by simpa only [cap 25 4 (by decide)] using lower25,last25⟩

#print axioms returning_phase_thirteen_thirteen_late_pair
end NeutralNineCap.EightBulkThirteenThirteenLatePair

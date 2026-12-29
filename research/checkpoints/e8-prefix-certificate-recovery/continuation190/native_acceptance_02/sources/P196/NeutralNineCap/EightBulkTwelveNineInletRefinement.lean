import P196.NeutralNineCap.EightBulkTwelveNineForwardRefinement

/-! The phase21 penultimate bound forces earlier actual incoming carries.
The same trace and the actual even16 first-cell equation are retained.
SOURCE_ONLY_UNCOMPILED; strict compilation, official object replay and
the permitted imported axiom audit remain outstanding. -/
namespace NeutralNineCap.EightBulkTwelveNineInletRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveNineForwardRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem middle_zero_arithmetic
    (q m n v w a b c d e f p : Nat)
    (hq : q≤1) (hm : m≤1) (hn : n≤1) (hv : v≤1) (hw : w≤1)
    (ha : a=9+2*q+m) (hb : b=(a+n)/10)
    (hc : c=(9+b)%10+(a+1)%10) (hd : d=(c+v)/10)
    (he : e=(3+b+d)%10+(3+b)%10) (hf : f=(e+w)/10)
    (hp : p=(10+f)%10+(e+1)%10) (bound : p≤8) :
    q=0 ∧ m=0 ∧ n=0 ∧ b=0 ∧ a=9 ∧ c=9 := by
  have qb : q=0 ∨ q=1 := by omega
  have mb : m=0 ∨ m=1 := by omega
  have nb : n=0 ∨ n=1 := by omega
  have vb : v=0 ∨ v=1 := by omega
  have wb : w=0 ∨ w=1 := by omega
  rcases qb with rfl | rfl <;>
    rcases mb with rfl | rfl <;>
    rcases nb with rfl | rfl <;>
    rcases vb with rfl | rfl <;>
    rcases wb with rfl | rfl <;>
    simp_all

private theorem trace_middle_zero
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (q : Nat) (hq : q≤1)
    (a1 : A 17 1=14+q) (a2 : A 17 2=14) (l172 : L 17 2=1)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5)
    (bound : A 21 4≤8) :
    q=0 ∧ L 17 1=0 ∧ L 18 1=0 ∧ L 18 2=0 ∧
    A 18 1=9 ∧ A 18 2=9 ∧ A 18 3=13 ∧ A 18 4=10 ∧ A 18 5=10 ∧
    A 19 2=9 ∧ A 19 3=3 ∧ A 19 4=5 ∧ A 19 5=2 := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have h172 : H 17 2=1 := by simpa [a2,h173] using tr.high 17 2 (by decide)
  have l173 : L 17 3=1 := by simpa [a2,l172] using tr.low 17 2 (by decide)
  have l174 : L 17 4=0 := by simpa [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b1 : A 18 1=9+2*q+L 17 1 := by
    have eqn := tr.odd 17 (by decide) 1 (by decide)
    have bit := tr.low_bound 17 1
    simp only [a1,h172] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have b2 : A 18 2=9 := by simpa [a2,l172,h173] using tr.odd 17 (by decide) 2 (by decide)
  have b3 : A 18 3=13 := by simpa [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have h182 : H 18 2=1 := by simpa [b2,h183] using tr.high 18 2 (by decide)
  have l183 : L 18 3=L 18 2 := by
    have eqn := tr.low 18 2 (by decide)
    have bit := tr.low_bound 18 2
    rw [b2] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have l184 : L 18 4=1 := by
    have eqn := tr.low 18 3 (by decide)
    have bit := tr.low_bound 18 3
    rw [b3] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c2 : A 19 2=(9+L 18 2)%10+(A 18 1+1)%10 := by
    simpa [b2,h182] using tr.even 18 (by decide) 2 (by decide) (by decide)
  have c3 : A 19 3=3+L 18 2 := by
    have eqn := tr.even 18 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 18 2
    simp only [b3,l183,b2,h183] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have l194 : L 19 4=0 := by
    have eqn := tr.low 19 3 (by decide)
    have bit18 := tr.low_bound 18 2
    have bit19 := tr.low_bound 19 3
    rw [c3] at eqn
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have d3 : A 20 3=(3+L 18 2+L 19 3)%10+(3+L 18 2)%10 := by
    simpa [c3,h194] using tr.odd 19 (by decide) 3 (by decide)
  have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have e4 : A 21 4=(10+L 20 4)%10+(A 20 3+1)%10 := by
    simpa [d4,h204] using tr.even 20 (by decide) 4 (by decide) (by decide)
  have out := middle_zero_arithmetic
    q (L 17 1) (L 18 1) (L 19 2) (L 20 3)
    (A 18 1) (L 18 2) (A 19 2) (L 19 3) (A 20 3) (L 20 4) (A 21 4)
    hq (tr.low_bound 17 1) (tr.low_bound 18 1)
    (tr.low_bound 19 2) (tr.low_bound 20 3)
    b1 (tr.low 18 1 (by decide)) c2 (tr.low 19 2 (by decide))
    d3 (tr.low 20 3 (by decide)) e4 bound
  rcases out with ⟨q0,l171,l181,l182,out1,out2⟩
  exact ⟨q0,l171,l181,l182,out1,b2,b3,b4,b5,out2,
    by simpa [l182] using c3,c4,c5⟩

private theorem trace_nineteen_first_low_zero
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (c1 : A 19 1=9) (c2 : A 19 2=9) (c3 : A 19 3=3)
    (c4 : A 19 4=5) (c5 : A 19 5=2) : L 19 1=0 := by
  have bit := tr.low_bound 19 1
  have notone : L 19 1≠1 := by
    intro l191
    have l192 : L 19 2=1 := by simpa [c1,l191] using tr.low 19 1 (by decide)
    have l193 : L 19 3=1 := by simpa [c2,l192] using tr.low 19 2 (by decide)
    have l194 : L 19 4=0 := by simpa [c3,l193] using tr.low 19 3 (by decide)
    have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
    have h196 : H 19 6=0 := tr.high_end 19
    have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
    have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
    have h193 : H 19 3=0 := by simpa [c3,h194] using tr.high 19 3 (by decide)
    have h192 : H 19 2=0 := by simpa [c2,h193] using tr.high 19 2 (by decide)
    have d1 : A 20 1=9 := by simpa [c1,l191,h192] using tr.odd 19 (by decide) 1 (by decide)
    have d2 : A 20 2=9 := by simpa [c2,l192,h193] using tr.odd 19 (by decide) 2 (by decide)
    have d3 : A 20 3=7 := by simpa [c3,l193,h194] using tr.odd 19 (by decide) 3 (by decide)
    have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
    have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
    have l202 : L 20 2=L 20 1 := by
      have eqn := tr.low 20 1 (by decide)
      have bit20 := tr.low_bound 20 1
      rw [d1] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have l203 : L 20 3=L 20 1 := by
      have eqn := tr.low 20 2 (by decide)
      have bit20 := tr.low_bound 20 1
      rw [d2,l202] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have l204 : L 20 4=0 := by
      have eqn := tr.low 20 3 (by decide)
      have bit20 := tr.low_bound 20 3
      rw [d3] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have l205 : L 20 5=1 := by simpa [d4,l204] using tr.low 20 4 (by decide)
    have h206 : H 20 6=1 := tr.high_end 20
    have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
    have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
    have h203 : H 20 3=0 := by simpa [d3,h204] using tr.high 20 3 (by decide)
    have e3 : A 21 3=16+L 20 1 := by
      have eqn := tr.even 20 (by decide) 3 (by decide) (by decide)
      have bit20 := tr.low_bound 20 1
      simp only [d3,l203,d2,h203] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have e4 : A 21 4=8 := by simpa [d4,l204,d3,h204] using tr.even 20 (by decide) 4 (by decide) (by decide)
    have e5 : A 21 5=5 := by simpa [d5,l205,d4,h205] using tr.even 20 (by decide) 5 (by decide) (by decide)
    have lows : L 21 5=0 ∧ L 23 5=0 := by
      rcases tail_terminal_classification A L H tr with hh | hh | hh | hh
      · have hx := hh.1; omega
      · have hx := hh.1; omega
      · exact ⟨hh.2.1,hh.2.2.2.2.1⟩
      · have hx := hh.1; omega
    have l214 : L 21 4=1 := by
      have eqn := tr.low 21 3 (by decide)
      have bit20 := tr.low_bound 20 1
      have bit21 := tr.low_bound 21 3
      rw [e3] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have h216 : H 21 6=0 := tr.high_end 21
    have h215 : H 21 5=0 := by simpa [e5,h216] using tr.high 21 5 (by decide)
    have h214 : H 21 4=0 := by simpa [e4,h215] using tr.high 21 4 (by decide)
    have f3 : 12≤A 22 3 ∧ A 22 3≤15 := by
      have eqn := tr.odd 21 (by decide) 3 (by decide)
      have bit20 := tr.low_bound 20 1
      have bit21 := tr.low_bound 21 3
      simp only [e3,h214] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have f4 : A 22 4=17 := by simpa [e4,l214,h215] using tr.odd 21 (by decide) 4 (by decide)
    have f5 : A 22 5=10 := by simpa [e5,lows.1,h216] using tr.odd 21 (by decide) 5 (by decide)
    have h226 : H 22 6=1 := tr.high_end 22
    have h225 : H 22 5=1 := by simpa [f5,h226] using tr.high 22 5 (by decide)
    have h224 : H 22 4=1 := by simpa [f4,h225] using tr.high 22 4 (by decide)
    have l224 : L 22 4=1 := by
      have eqn := tr.low 22 3 (by decide)
      have bit22 := tr.low_bound 22 3
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have l225 : L 22 5=1 := by simpa [f4,l224] using tr.low 22 4 (by decide)
    have g3 : 11≤A 23 3 ∧ A 23 3≤14 := by
      have eqn := tr.crop22 3 (by decide)
      simp only [f4,l224,h224] at eqn
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have g4 : A 23 4=9 := by simpa [f5,l225,f4,h225] using tr.crop22 4 (by decide)
    have l234 : L 23 4=1 := by
      have eqn := tr.low 23 3 (by decide)
      have bit23 := tr.low_bound 23 3
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    have l235 : L 23 5=1 := by simpa [g4,l234] using tr.low 23 4 (by decide)
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega

/-- Terminal consistency constrains the earlier incoming scans on one trace. -/
theorem trace_nine_forced_inlets
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (q : Nat) (hq : q≤1)
    (a1 : A 17 1=14+q) (a2 : A 17 2=14) (l172 : L 17 2=1)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5)
    (first : 5≤A 17 0) (bound : A 21 4≤8) :
    q=0 ∧ L 17 0=0 ∧ L 17 1=0 ∧ L 18 0=0 ∧ L 18 1=0 ∧
    L 18 2=0 ∧ L 19 1=0 ∧ A 17 0=9 ∧ A 18 0=9 ∧
    A 19 1=9 ∧ A 19 2=9 := by
  have mid := trace_middle_zero A L H tr q hq a1 a2 l172 a3 a4 a5 bound
  rcases mid with ⟨q0,l171,l181,l182,b1,b2,b3,b4,b5,c2,c3,c4,c5⟩
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have h172 : H 17 2=1 := by simpa [a2,h173] using tr.high 17 2 (by decide)
  have h171 : H 17 1=1 := by simpa [a1,q0,h172] using tr.high 17 1 (by decide)
  have front : A 17 0=9 ∧ L 17 0=0 ∧ A 18 0=9 ∧ L 18 0=0 := by
    have scan17 := tr.low 17 0 (by decide)
    have scan18 := tr.low 18 0 (by decide)
    have step17 := tr.odd 17 (by decide) 0 (by decide)
    have bit17 := tr.low_bound 17 0
    have bit18 := tr.low_bound 18 0
    rw [l171] at scan17
    rw [l181] at scan18
    rw [h171] at step17
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  rcases front with ⟨a0,l170,b0,l180⟩
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have h182 : H 18 2=1 := by simpa [b2,h183] using tr.high 18 2 (by decide)
  have h181 : H 18 1=1 := by simpa [b1,h182] using tr.high 18 1 (by decide)
  have c1 : A 19 1=9 := by simpa [b1,l181,b0,h181] using tr.even 18 (by decide) 1 (by decide) (by decide)
  have l191 := trace_nineteen_first_low_zero A L H tr c1 c2 c3 c4 c5
  exact ⟨q0,l170,l171,l180,l181,l182,l191,a0,b0,c1,c2⟩

/-- The actual first cell lower bound comes from even16, with no extra cap input. -/
theorem returning_phase_thirteen_nine_forced_inlets
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : EightBulkLateTerminalBoundary.capCell k R 13 6=9) (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3) (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7) (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    tailLow k R 15 1=0 ∧ EightBulkLateTerminalBoundary.capCell k R 16 6=5 ∧
    EightBulkLateTerminalBoundary.capCell k R 17 6=9 ∧ EightBulkLateTerminalBoundary.capCell k R 17 5=14 ∧
    tailLow k R 17 0=0 ∧ tailLow k R 17 1=0 ∧
    EightBulkLateTerminalBoundary.capCell k R 18 6=9 ∧ tailLow k R 18 0=0 ∧
    tailLow k R 18 1=0 ∧ tailLow k R 18 2=0 ∧
    tailLow k R 19 1=0 ∧ EightBulkLateTerminalBoundary.capCell k R 19 5=9 ∧ EightBulkLateTerminalBoundary.capCell k R 19 4=9 := by
  have forward := returning_phase_thirteen_nine_forward_profile
    k R hk h hw h0 h1 h2 h3 h4 h5
  have terminal := returning_phase_thirteen_nine_terminal_profile
    k R hk h hw h0 h1 h2 h3 h4 h5
  rcases forward with ⟨d0,_,_,a1,a2,l172,a3,a4,a5⟩
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
  have crop : (rightFrameAt 16).targetLeft.length=0 := rfl
  have parity : 16%2=0 := by decide
  have step := right_cap_interior_step 16 j (Q 16) (Q 17)
    (existingPhaseElevenEdge k R hk h 16)
    (by dsimp only [j]; omega)
    (by rw [hlen]; dsimp only [j]; omega)
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero,hlen]; dsimp only [j]; omega)
  have eqn : tailCell k R 17 0=
      (tailCell k R 16 0+tailLow k R 16 0)%10+
      (cell (Q 16) (j-1)+tailHigh k R 16 0)%10 := by
    simpa only [tailCell,tailLow,tailHigh,Q,j,cell,crop,Nat.sub_zero,
      parity,ite_true,Nat.add_zero] using step
  have d0t : tailCell k R 16 0=5+tailLow k R 15 1 := (cap 16 0 (by decide)).trans d0
  have first : 5≤tailCell k R 17 0 := by
    have bit15 := tr.low_bound 15 1
    have bit16 := tr.low_bound 16 0
    have lower : 5≤(tailCell k R 16 0+tailLow k R 16 0)%10 := by
      rw [d0t]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
    rw [eqn]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.add_zero, Nat.reduceDiv, Nat.reduceMod] at * <;> omega
  have bound : tailCell k R 21 4≤8 := by
    simpa only [cap 21 4 (by decide)] using terminal.2.2.2.2.2.2
  have out := trace_nine_forced_inlets
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (tailLow k R 15 1) (tr.low_bound 15 1)
    ((cap 17 1 (by decide)).trans a1) ((cap 17 2 (by decide)).trans a2)
    l172 ((cap 17 3 (by decide)).trans a3)
    ((cap 17 4 (by decide)).trans a4) ((cap 17 5 (by decide)).trans a5)
    first bound
  rcases out with ⟨q0,l170,l171,l180,l181,l182,l191,a0,b0,c1,c2⟩
  refine ⟨q0,?_,?_,?_,l170,l171,?_,l180,l181,l182,l191,?_,?_⟩
  · simpa [q0] using d0
  · simpa only [cap 17 0 (by decide)] using a0
  · simpa [q0] using a1
  · simpa only [cap 18 0 (by decide)] using b0
  · simpa only [cap 19 1 (by decide)] using c1
  · simpa only [cap 19 2 (by decide)] using c2

#print axioms trace_nine_forced_inlets
#print axioms returning_phase_thirteen_nine_forced_inlets
end NeutralNineCap.EightBulkTwelveNineInletRefinement

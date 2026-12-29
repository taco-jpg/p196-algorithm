import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! A new actual phase17 third-column restriction above the fixed last pair5,5.
Only the accepted late terminal classification is consumed.
The numerical helper isolates64 new scalar assignments; its use is bound
to the SAME actual return through actual_tail_trace.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenSmallThirdProfile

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

private theorem small_third_arithmetic (s r q m n b d e f : Nat)
    (small : s=4 ∨ s=5 ∨ s=6 ∨ s=7)
    (hr : r≤1) (hq : q≤1) (hm : m≤1) (hn : n≤1)
    (hb : b=(2*s+r+q)/10+(2*s+r+1)%10)
    (hd : d=(b+m)%10+b%10)
    (he : e=4+(b+m)/10)
    (hf : f=e+(d+n)/10+d%10)
    (allowed : f=0 ∨ f=2 ∨ f=5 ∨ f=7) :
    (s=4 ∧ r=1 ∧ m=1 ∧ f=5+2*q) ∨
    (s=6 ∧ r=1 ∧ m=0 ∧ f=5) ∨
    (s=7 ∧ r=0 ∧ m=0 ∧ f=7) := by
  have bits (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
  rcases small with rfl | rfl | rfl | rfl <;>
    rcases bits r hr with rfl | rfl <;>
    rcases bits q hq with rfl | rfl <;>
    rcases bits m hm with rfl | rfl <;>
    rcases bits n hn with rfl | rfl <;> simp_all

private theorem trace_small_third_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (small : A 17 3=4 ∨ A 17 3=5 ∨ A 17 3=6 ∨ A 17 3=7)
    (a4 : A 17 4=5) (a5 : A 17 5=5) :
    (A 17 3=4 ∧ L 17 3=1 ∧ L 19 4=1 ∧ A 21 5=5+2*L 18 3) ∨
    (A 17 3=6 ∧ L 17 3=1 ∧ L 19 4=0 ∧ A 21 5=5) ∨
    (A 17 3=7 ∧ L 17 3=0 ∧ L 19 4=0 ∧ A 21 5=7) := by
  have smallBound : A 17 3≤7 := by rcases small with h4 | h5 | h6 | h7 <;> omega
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have l174 : L 17 4=0 := by
    have eqn := tr.low 17 3 (by decide)
    have bit := tr.low_bound 17 3
    simp only [Nat.reduceAdd] at eqn
    omega
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b3 : A 18 3=2*A 17 3+L 17 3 := by
    have eqn := tr.odd 17 (by decide) 3 (by decide)
    have bit := tr.low_bound 17 3
    simp only [h174,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have l184 : L 18 4=(2*A 17 3+L 17 3+L 18 3)/10 := by
    simpa only [b3,Nat.reduceAdd] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by
    have eqn := tr.low 18 4 (by decide)
    have bit := tr.low_bound 18 4
    simp only [b4,Nat.reduceAdd] at eqn
    omega
  have c4mid : A 19 4=L 18 4+(A 18 3+1)%10 := by
    have eqn := tr.even 18 (by decide) 4 (by decide) (by decide)
    have bit := tr.low_bound 18 4
    simp only [b4,h184,Nat.reduceAdd,Nat.reduceSub] at eqn
    omega
  have c4 : A 19 4=(2*A 17 3+L 17 3+L 18 3)/10+
      (2*A 17 3+L 17 3+1)%10 := by
    simpa only [l184,b3] using c4mid
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have l195 : L 19 5=(A 19 4+L 19 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 19 4 (by decide)
  have d4 : A 20 4=(A 19 4+L 19 4)%10+A 19 4%10 := by
    simpa only [h195,Nat.reduceAdd,Nat.add_zero] using tr.odd 19 (by decide) 4 (by decide)
  have d5mid : A 20 5=4+L 19 5 := by
    have eqn := tr.odd 19 (by decide) 5 (by decide)
    have bit := tr.low_bound 19 5
    simp only [c5,h196,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at eqn
    omega
  have d5 : A 20 5=4+(A 19 4+L 19 4)/10 := by simpa only [l195] using d5mid
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by
    have eqn := tr.high 20 5 (by decide)
    have bit := tr.low_bound 19 5
    simp only [d5mid,h206,Nat.reduceAdd] at eqn
    omega
  have l205 : L 20 5=(A 20 4+L 20 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 20 4 (by decide)
  have f21mid : A 21 5=A 20 5+L 20 5+A 20 4%10 := by
    have eqn := tr.even 20 (by decide) 5 (by decide) (by decide)
    have bit19 := tr.low_bound 19 5
    have bit20 := tr.low_bound 20 5
    simp only [h205,Nat.reduceAdd,Nat.reduceSub,Nat.add_zero] at eqn
    omega
  have f21 : A 21 5=A 20 5+(A 20 4+L 20 4)/10+A 20 4%10 := by
    simpa only [l205] using f21mid
  have allowed : A 21 5=0 ∨ A 21 5=2 ∨ A 21 5=5 ∨ A 21 5=7 := by
    rcases tail_terminal_classification A L H tr with h0 | h2 | h5 | h7
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr h7.1))
  exact small_third_arithmetic (A 17 3) (L 17 3) (L 18 3)
    (L 19 4) (L 20 4) (A 19 4) (A 20 4) (A 20 5) (A 21 5)
    small (tr.low_bound 17 3) (tr.low_bound 18 3)
    (tr.low_bound 19 4) (tr.low_bound 20 4) c4 d4 d5 f21 allowed

/-- The third-from-right5 alternative is absent; all retained carries are actual. -/
theorem returning_phase_seventeen_small_third_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (small : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=4 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=5 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=4 ∧
      tailLow k R 17 3=1 ∧ tailLow k R 19 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5+2*tailLow k R 18 3) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
      tailLow k R 17 3=1 ∧ tailLow k R 19 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7 ∧
      tailLow k R 17 3=0 ∧ tailLow k R 19 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=7) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have smallA : tailCell k R 17 3=4 ∨ tailCell k R 17 3=5 ∨
      tailCell k R 17 3=6 ∨ tailCell k R 17 3=7 := by
    simpa only [cap 17 3 (by decide)] using small
  have out := trace_small_third_profile (tailCell k R) (tailLow k R) (tailHigh k R)
    tr smallA ((cap 17 4 (by decide)).trans a4) ((cap 17 5 (by decide)).trans a5)
  simpa only [cap 17 3 (by decide),cap 21 5 (by decide)] using out

#print axioms returning_phase_seventeen_small_third_profile
end NeutralNineCap.EightBulkSeventeenSmallThirdProfile

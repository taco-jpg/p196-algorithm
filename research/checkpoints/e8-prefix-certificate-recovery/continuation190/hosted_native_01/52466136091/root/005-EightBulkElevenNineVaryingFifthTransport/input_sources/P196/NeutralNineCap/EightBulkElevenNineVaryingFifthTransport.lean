import P196.NeutralNineCap.EightBulkLateTerminalBoundary
import P196.NeutralNineCap.EightBulkThirteenLateCarry

/-! Varying-fifth transport for the SAME positive 304*k return.
The accepted Q13 theorem supplies the actual phase12 fifth entering zero.
The new scope leaves the original phase11 sixth cell arbitrary and records
the exact phase13 fifth formula and its C12 equivalence.
SOURCE_ONLY_UNCOMPILED. No new kernel acceptance is asserted. -/
namespace NeutralNineCap.EightBulkElevenNineVaryingFifthTransport

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkThirteenLateCarry
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem incoming_one_zero_image_range (z c b d : Nat)
    (hc : c≤1) (hd : d≤1)
    (incoming : (z+c)/10=1)
    (image : b=(z+c)%10+z%10)
    (outgoing : (b+d)/10=0) :
    9≤z ∧ z≤14 ∧ b≤9 := by
  have hzlow : 9≤z := by omega
  have hzhigh : z≤19 := by omega
  have hb : b≤9 := by omega
  by_cases hz : z<10
  · exact ⟨hzlow,by omega,hb⟩
  · have zmod : z%10=z-10 := by omega
    have zcmod : (z+c)%10=z+c-10 := by omega
    rw [zmod,zcmod] at image
    exact ⟨hzlow,by omega,hb⟩

private theorem trace_nine_tail_varying_fifth
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a1 : A 11 1=9) (a2 : A 11 2=6)
    (a3 : A 11 3=6) (a4 : A 11 4=2) (a5 : A 11 5=5)
    (l111 : L 11 1=1) (l121 : L 12 1=0) :
    9≤A 11 0 ∧ A 11 0≤14 ∧ A 12 0≤9 ∧
    A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
    A 13 1=9+(A 12 0+1)%10 ∧
    A 13 2=3 ∧ A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5 := by
  have h116 : H 11 6=0 := tr.high_end 11
  have h115 : H 11 5=0 := by simpa [a5,h116] using tr.high 11 5 (by decide)
  have h114 : H 11 4=0 := by simpa [a4,h115] using tr.high 11 4 (by decide)
  have h113 : H 11 3=0 := by simpa [a3,h114] using tr.high 11 3 (by decide)
  have h112 : H 11 2=0 := by simpa [a2,h113] using tr.high 11 2 (by decide)
  have h111 : H 11 1=0 := by simpa [a1,h112] using tr.high 11 1 (by decide)
  have l112 : L 11 2=1 := by simpa [a1,l111] using tr.low 11 1 (by decide)
  have l113 : L 11 3=0 := by simpa [a2,l112] using tr.low 11 2 (by decide)
  have l114 : L 11 4=0 := by simpa [a3,l113] using tr.low 11 3 (by decide)
  have l115 : L 11 5=0 := by simpa [a4,l114] using tr.low 11 4 (by decide)
  have b0 : A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 := by
    simpa only [h111,Nat.add_zero] using tr.odd 11 (by decide) 0 (by decide)
  have b1 : A 12 1=9 := by simpa [a1,l111,h112] using tr.odd 11 (by decide) 1 (by decide)
  have b2 : A 12 2=13 := by simpa [a2,l112,h113] using tr.odd 11 (by decide) 2 (by decide)
  have b3 : A 12 3=12 := by simpa [a3,l113,h114] using tr.odd 11 (by decide) 3 (by decide)
  have b4 : A 12 4=4 := by simpa [a4,l114,h115] using tr.odd 11 (by decide) 4 (by decide)
  have b5 : A 12 5=10 := by simpa [a5,l115,h116] using tr.odd 11 (by decide) 5 (by decide)
  have h126 : H 12 6=1 := tr.high_end 12
  have h125 : H 12 5=1 := by simpa [b5,h126] using tr.high 12 5 (by decide)
  have h124 : H 12 4=0 := by simpa [b4,h125] using tr.high 12 4 (by decide)
  have h123 : H 12 3=1 := by simpa [b3,h124] using tr.high 12 3 (by decide)
  have h122 : H 12 2=1 := by simpa [b2,h123] using tr.high 12 2 (by decide)
  have h121 : H 12 1=1 := by simpa [b1,h122] using tr.high 12 1 (by decide)
  have l122 : L 12 2=0 := by simpa [b1,l121] using tr.low 12 1 (by decide)
  have l123 : L 12 3=1 := by simpa [b2,l122] using tr.low 12 2 (by decide)
  have l124 : L 12 4=1 := by simpa [b3,l123] using tr.low 12 3 (by decide)
  have l125 : L 12 5=0 := by simpa [b4,l124] using tr.low 12 4 (by decide)
  have c1 : A 13 1=9+(A 12 0+1)%10 := by
    simpa [b1,l121,h121] using tr.even 12 (by decide) 1 (by decide) (by decide)
  have c2 : A 13 2=3 := by simpa [b2,l122,b1,h122] using tr.even 12 (by decide) 2 (by decide) (by decide)
  have c3 : A 13 3=7 := by simpa [b3,l123,b2,h123] using tr.even 12 (by decide) 3 (by decide) (by decide)
  have c4 : A 13 4=7 := by simpa [b4,l124,b3,h124] using tr.even 12 (by decide) 4 (by decide) (by decide)
  have c5 : A 13 5=5 := by simpa [b5,l125,b4,h125] using tr.even 12 (by decide) 5 (by decide) (by decide)
  have range := incoming_one_zero_image_range
    (A 11 0) (L 11 0) (A 12 0) (L 12 0)
    (tr.low_bound 11 0) (tr.low_bound 12 0)
    (by simpa only [Nat.zero_add,l111] using (tr.low 11 0 (by decide)).symm)
    b0
    (by simpa only [Nat.zero_add,l121] using (tr.low 12 0 (by decide)).symm)
  exact ⟨range.1,range.2.1,range.2.2,b0,c1,c2,c3,c4,c5⟩

private theorem fifth_fifteen_iff (z c b y : Nat)
    (hzlow : 9≤z) (hzhigh : z≤14) (hc : c≤1) (hb : b≤9)
    (image : b=(z+c)%10+z%10)
    (fifth : y=9+(b+1)%10) :
    y=15 ↔ z=12 ∧ c=1 := by
  by_cases hz : z<10
  · have z9 : z=9 := by omega
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> simp_all
  · have zmod : z%10=z-10 := by omega
    have zcmod : (z+c)%10=z+c-10 := by omega
    rw [zmod,zcmod] at image
    constructor
    · intro hy
      have b5 : b=5 := by omega
      omega
    · rintro ⟨hz12,hc1⟩
      have b5 : b=5 := by omega
      simpa only [b5] using fifth

/-- Exact necessary transport without fixing the original sixth coefficient. -/
theorem returning_phase_eleven_nine_varying_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (inlet11 : fifthLastLowAtEleven k R=1) :
    tailLow k R 12 1=0 ∧
    9≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6≤14 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 6≤9 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 6=
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6+tailLow k R 11 0)%10+
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6%10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=
      9+(NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 6+1)%10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have hj : 2+(R 0).length+1=3+(R 0).length := by omega
  have l111 : tailLow k R 11 1=1 := by
    simpa only [tailLow,fifthLastLowAtEleven,hj] using inlet11
  have acceptedZero :=
    returning_phase_eleven_nine_fifth_low_twelve_zero k R hk h (by omega)
      a1 a2 a3 a4 a5 inlet11
  have l121 : tailLow k R 12 1=0 := by
    simpa only [tailLow,fifthLastLowAtTwelve,hj] using acceptedZero
  have out := trace_nine_tail_varying_fifth
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 11 1 (by decide)).trans a1)
    ((cap 11 2 (by decide)).trans a2)
    ((cap 11 3 (by decide)).trans a3)
    ((cap 11 4 (by decide)).trans a4)
    ((cap 11 5 (by decide)).trans a5) l111 l121
  refine ⟨l121,?_⟩
  simpa only [cap 11 0 (by decide),cap 12 0 (by decide),
    cap 13 1 (by decide),cap 13 2 (by decide),cap 13 3 (by decide),
    cap 13 4 (by decide),cap 13 5 (by decide)] using out

/-- The C12 fifth value is equivalent to the original sixth12/incoming1 pair. -/
theorem returning_phase_eleven_nine_c12_equivalence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (inlet11 : fifthLastLowAtEleven k R=1) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ↔
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12 ∧
      tailLow k R 11 0=1) := by
  rcases returning_phase_eleven_nine_varying_fifth_profile
    k R hk h hw a1 a2 a3 a4 a5 inlet11 with
    ⟨_,zlo,zhi,bhi,image,fifth,_,_,_,_⟩
  exact fifth_fifteen_iff _ _ _ _ zlo zhi
    ((actual_tail_trace k R hk h hw).low_bound 11 0) bhi image fifth

#print axioms returning_phase_eleven_nine_varying_fifth_profile
#print axioms returning_phase_eleven_nine_c12_equivalence
end NeutralNineCap.EightBulkElevenNineVaryingFifthTransport

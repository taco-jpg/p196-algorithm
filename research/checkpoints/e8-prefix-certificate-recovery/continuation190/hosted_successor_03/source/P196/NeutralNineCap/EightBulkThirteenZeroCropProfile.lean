import P196.NeutralNineCap.EightBulkSeventeenMiddleFourthRestriction
import P196.NeutralNineCap.EightBulkThirteenVaryingFifthRestriction

/-! Uniform zero crop carry above the actual phase13 last4[3,7,7,5].
This refines the common phase11 sixth to10 or the pair12/incoming1.
No pending Late26 theorem is used. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenZeroCropProfile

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
open NeutralNineCap.EightBulkElevenNineVaryingFifthTransport
open NeutralNineCap.EightBulkSeventeenSmallThirdProfile
open NeutralNineCap.EightBulkSeventeenMiddleFourthRestriction
open NeutralNineCap.EightBulkThirteenVaryingFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingZeroCropVaryingTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenVaryingFifthRestriction
    `NeutralNineCap.EightBulkThirteenVaryingFifthRestriction.trace_varying_fifth_crop))

/-- A nonzero crop carry would produce excluded third5 or a third7/fourth≥6. -/
theorem returning_phase_thirteen_crop_fifteen_low_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    tailLow k R 15 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=4+2*tailLow k R 13 2 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  rcases existingZeroCropVaryingTrace
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 2 (by decide)).trans a2) ((cap 13 3 (by decide)).trans a3)
    ((cap 13 4 (by decide)).trans a4) ((cap 13 5 (by decide)).trans a5) with
    ⟨_,_,_,_,_,_,_,fourth,third,last2,last1⟩
  have last2Cap : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 :=
    (cap 17 4 (by decide)).symm.trans last2
  have last1Cap : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 :=
    (cap 17 5 (by decide)).symm.trans last1
  have smallA : tailCell k R 17 3=4 ∨ tailCell k R 17 3=5 ∨
      tailCell k R 17 3=6 ∨ tailCell k R 17 3=7 := by
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    omega
  have smallCap : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=4 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=5 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7 := by
    simpa only [cap 17 3 (by decide)] using smallA
  have profile := returning_phase_seventeen_small_third_profile k R hk h hw
    smallCap last2Cap last1Cap
  have zero : tailLow k R 15 3=0 := by
    have bits15 : tailLow k R 15 3=0 ∨ tailLow k R 15 3=1 := by
      have bit := tr.low_bound 15 3
      omega
    rcases bits15 with good | one
    · exact good
    · have bits13 : tailLow k R 13 2=0 ∨ tailLow k R 13 2=1 := by
        have bit := tr.low_bound 13 2
        omega
      rcases bits13 with s0 | s1
      · have thirdFive : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=5 := by
          have eqn : tailCell k R 17 3=5 := by omega
          exact (cap 17 3 (by decide)).symm.trans eqn
        rcases profile with h4 | h6 | h7 <;> omega
      · have thirdSeven : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7 := by
          have eqn : tailCell k R 17 3=7 := by omega
          exact (cap 17 3 (by decide)).symm.trans eqn
        have upper := returning_phase_seventeen_seven_fourth_le_five
          k R hk h hw thirdSeven last2Cap last1Cap
        have lower : 6≤tailCell k R 17 2 := by omega
        have lowerCap : 6≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4 := by
          simpa only [cap 17 2 (by decide)] using lower
        omega
  have thirdCap : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=
      4+2*tailLow k R 13 2 := by
    have actual : tailCell k R 17 3=4+2*tailLow k R 13 2 := by simpa only [zero,Nat.add_zero] using third
    exact (cap 17 3 (by decide)).symm.trans actual
  exact ⟨zero,thirdCap,last2Cap,last1Cap⟩

private theorem low_crop_fifth_values (y p t s U q C : Nat)
    (hylo : 10≤y) (hyhi : y≤18) (hp : p≤1) (ht : t≤1)
    (hs : s=(y+p)/10) (hU : U=(y+p)%10+y%10)
    (hq : q=(U+t)/10) (hC : C=6+s+q+U%10) (hc : C≤9) :
    s=1 ∧ (y=10 ∨ y=11 ∨ y=15) ∧ (y=11 → p=0) := by
  have s1 : s=1 := by omega
  have ymod : y%10=y-10 := by omega
  have ypmod : (y+p)%10=y+p-10 := by omega
  rw [ymod,ypmod] at hU
  have uBound : U≤17 := by omega
  have qBound : q≤1 := by omega
  by_cases low : U<10
  · have umod : U%10=U := Nat.mod_eq_of_lt low
    rw [umod] at hC
    have uSmall : U≤2 := by omega
    have q0 : q=0 := by omega
    refine ⟨s1,?_,?_⟩ <;> omega
  · have umod : U%10=U-10 := by omega
    have q1 : q=1 := by omega
    rw [umod] at hC
    refine ⟨s1,?_,?_⟩ <;> omega

/-- The actual coefficient bound and zero crop leave only fifth10,11,15. -/
theorem returning_phase_thirteen_nine_lower_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (lower : 9≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15) ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 →
      tailLow k R 13 1=0) ∧
    tailLow k R 13 2=1 ∧ tailLow k R 15 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have zero := returning_phase_thirteen_crop_fifteen_low_zero k R hk h hw a2 a3 a4 a5
  have restricted := returning_phase_thirteen_varying_fifth_restrictions k R hk h hw a2 a3 a4 a5
  have lowerTen : 10≤tailCell k R 13 1 := by
    have noNine := restricted.1
    have mapped := cap 13 1 (by decide)
    simp only [Nat.reduceSub] at mapped
    omega
  have upper : tailCell k R 13 1≤18 :=
    existingPhaseElevenCellBound (fullRow k R 13)
      (existingPhaseElevenEdge k R hk h 13).1 (2+(R 0).length+1)
  rcases existingZeroCropVaryingTrace
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 2 (by decide)).trans a2) ((cap 13 3 (by decide)).trans a3)
    ((cap 13 4 (by decide)).trans a4) ((cap 13 5 (by decide)).trans a5) with
    ⟨Ueq,seq,qeq,Ceq,veq,_,_,_,_,_,_⟩
  have cSmall : tailCell k R 15 2≤9 := by
    have v0 := zero.1
    omega
  have values := low_crop_fifth_values
    (tailCell k R 13 1) (tailLow k R 13 1) (tailLow k R 14 1)
    (tailLow k R 13 2) (tailCell k R 14 1) (tailLow k R 14 2)
    (tailCell k R 15 2) lowerTen upper
    (tr.low_bound 13 1) (tr.low_bound 14 1) seq Ueq qeq Ceq cSmall
  have three : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 := by
    simpa only [cap 13 1 (by decide)] using values.2.1
  have eleven : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 →
      tailLow k R 13 1=0 := by
    simpa only [cap 13 1 (by decide)] using values.2.2
  have third : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 := by
    simpa only [values.1] using zero.2.1
  exact ⟨three,eleven,values.1,zero.1,third,zero.2.2.1,zero.2.2.2⟩

private theorem original_three_pairs (z c b y : Nat)
    (hzlo : 10≤z) (hzhi : z≤14) (hc : c≤1) (hb : b≤9)
    (image : b=(z+c)%10+z%10) (fifth : y=9+(b+1)%10)
    (values : y=10 ∨ y=11 ∨ y=15) :
    (z=10 ∧ c=0 ∧ y=10) ∨
    (z=10 ∧ c=1 ∧ y=11) ∨
    (z=12 ∧ c=1 ∧ y=15) := by
  have zmod : z%10=z-10 := by omega
  have zcmod : (z+c)%10=z+c-10 := by omega
  rw [zmod,zcmod] at image
  rcases values with h10 | h11 | h15 <;> omega

/-- Three correlated original pairs, with the SAME actual zero crop and later suffix. -/
theorem returning_phase_eleven_nine_sixth_ten_twelve_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (inlet11 : fifthLastLowAtEleven k R=1) :
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=10 ∧
       tailLow k R 11 0=0 ∧
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=10 ∧
       tailLow k R 11 0=1 ∧
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 ∧
       tailLow k R 13 1=0) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12 ∧
       tailLow k R 11 0=1 ∧
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)) ∧
    tailLow k R 15 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  rcases returning_phase_eleven_nine_varying_fifth_profile
    k R hk h hw a1 a2 a3 a4 a5 inlet11 with
    ⟨_,_,zhi,bhi,image,fifth,t2,t3,t4,t5⟩
  have stronger := returning_phase_eleven_nine_sixth_restrictions
    k R hk h hw a1 a2 a3 a4 a5 inlet11
  have lower : 9≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5 := by omega
  rcases returning_phase_thirteen_nine_lower_fifth_profile
    k R hk h hw lower t2 t3 t4 t5 with
    ⟨values,eleven,_,zero,third,last2,last1⟩
  have pairs := original_three_pairs _ _ _ _ stronger.1 zhi
    ((actual_tail_trace k R hk h hw).low_bound 11 0) bhi image fifth values
  refine ⟨?_,zero,third,last2,last1⟩
  rcases pairs with p10 | p11 | p15
  · exact Or.inl p10
  · exact Or.inr (Or.inl ⟨p11.1,p11.2.1,p11.2.2,eleven p11.2.2⟩)
  · exact Or.inr (Or.inr p15)

#print axioms returning_phase_thirteen_crop_fifteen_low_zero
#print axioms returning_phase_thirteen_nine_lower_fifth_profile
#print axioms returning_phase_eleven_nine_sixth_ten_twelve_profile
end NeutralNineCap.EightBulkThirteenZeroCropProfile

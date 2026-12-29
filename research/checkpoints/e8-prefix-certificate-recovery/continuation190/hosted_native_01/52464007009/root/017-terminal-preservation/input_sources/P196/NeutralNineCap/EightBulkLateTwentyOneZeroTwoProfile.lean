import P196.NeutralNineCap.EightBulkLateTwentyFiveUniversal

/-! Correlated actual phase21 zero/two terminal profiles.
The original return and every carry coordinate are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateTwentyOneZeroTwoProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyFiveUniversal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingZeroTwoPredecessorSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentySixSevenResidual
    `NeutralNineCap.EightBulkLateTwentySixSevenResidual.predecessor_seven_profile))

private theorem predecessor_zero_profile (c d z : Nat)
    (hc : 0<c) (hz : z≤1)
    (scan : (c+z)/10=0)
    (step : d=(c+z)%10+c%10)
    (target : d=1 ∨ d=10) : c=5 ∧ z=0 ∧ d=10 := by
  have small : c+z<10 := by omega
  have cellSmall : c<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt cellSmall] at step
  omega

private theorem predecessor_two_profile (c d z : Nat)
    (hc : c≤15) (hz : z≤1)
    (scan : (c+z)/10=1)
    (step : d=(c+z)%10+c%10)
    (target : d=1 ∨ d=10) :
    (c=10 ∧ z=1 ∧ d=1) ∨ (c=15 ∧ z=0 ∧ d=10) := by
  by_cases small : c≤14
  · exact Or.inl (existingZeroTwoPredecessorSeven c d z small hz scan step target)
  · have atFifteen : c=15 := by omega
    subst c
    rcases existingCarry06BitCases z hz with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan step <;> omega

private theorem crop_zero_predecessor_profile (b l y : Nat)
    (hb : b≤18) (hl : l≤1) (hy : y≤1)
    (scan : (b+l)/10=1)
    (step : 5=1+((b+l)%10+b%10+y)/10+((b+l)%10+b%10)%10) :
    (b=12 ∧ l=0) ∨ (b=16 ∧ l=1) := by
  have lower : 9≤b := by omega
  have candidates : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
      b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases existingCarry06BitCases l hl with rfl | rfl <;>
    rcases existingCarry06BitCases y hy with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan step <;> omega

private theorem crop_two_predecessor_profile (b l y c : Nat)
    (hb : b≤18) (hl : l≤1) (hy : y≤1)
    (scan : (b+l)/10=1)
    (step : c=5+((b+l)%10+b%10+y)/10+((b+l)%10+b%10)%10)
    (target : c=10 ∨ c=15) :
    (b=12 ∧ l=1 ∧ c=10) ∨ (b=17 ∧ l=0 ∧ c=10) ∨
    (b=9 ∧ l=1 ∧ y=1 ∧ c=15) ∨ (b=14 ∧ l=1 ∧ y=1 ∧ c=15) := by
  have lower : 9≤b := by omega
  have candidates : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
      b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases existingCarry06BitCases l hl with rfl | rfl <;>
    rcases existingCarry06BitCases y hy with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan step <;> omega

private theorem trace_small_terminal_support
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (small21 : A 21 5≤2) (last22 : A 22 5=1 ∨ A 22 5=5)
    (small23 : A 23 5≤6) :
    A 22 4=(A 21 4+L 21 4)%10+A 21 4%10 ∧
    A 23 4=A 22 5+(A 22 4+L 22 4)/10+A 22 4%10 ∧
    A 24 4=(A 23 4+L 23 4)%10+A 23 4%10 ∧
    0<A 23 4 ∧ A 23 4≤A 22 5+10 := by
  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by
    have eqn := tr.high 21 5 (by decide)
    simp only [Nat.reduceAdd,h216,Nat.add_zero] at eqn
    omega
  have a224 : A 22 4=(A 21 4+L 21 4)%10+A 21 4%10 := by
    simpa only [Nat.reduceAdd,h215,Nat.add_zero] using tr.odd 21 (by decide) 4 (by decide)
  have bound22 : 1≤A 22 5 ∧ A 22 5≤5 := by omega
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=0 := by
    have eqn := tr.high 22 5 (by decide)
    simp only [Nat.reduceAdd,h226] at eqn
    omega
  have l225 : L 22 5=(A 22 4+L 22 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 22 4 (by decide)
  have lowSmall : A 22 5+L 22 5<10 := by
    have bit := tr.low_bound 22 5
    omega
  have a234 : A 23 4=A 22 5+(A 22 4+L 22 4)/10+A 22 4%10 := by
    have eqn := tr.crop22 4 (by decide)
    simp only [Nat.reduceAdd,h225,Nat.add_zero] at eqn
    rw [Nat.mod_eq_of_lt lowSmall,l225] at eqn
    exact eqn
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by
    have eqn := tr.high 23 5 (by decide)
    simp only [Nat.reduceAdd,h236,Nat.add_zero] at eqn
    omega
  have a244 : A 24 4=(A 23 4+L 23 4)%10+A 23 4%10 := by
    simpa only [Nat.reduceAdd,h235,Nat.add_zero] using tr.odd 23 (by decide) 4 (by decide)
  have carryBound : (A 22 4+L 22 4)/10≤1 := by
    rw [←l225]
    exact tr.low_bound 22 5
  have residueBound : A 22 4%10<10 := Nat.mod_lt _ (by decide)
  exact ⟨a224,a234,a244,by omega,by omega⟩

/-- Original terminal0 retains both exact predecessor carries. -/
theorem returning_phase_twenty_one_last_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=0) :
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=12 ∧ tailLow k R 21 4=0) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=16 ∧ tailLow k R 21 4=1)) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
    tailLow k R 23 4=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have a215 : tailCell k R 21 5=0 := (cap 21 5 (by decide)).trans last
  have terminal :
      tailLow k R 21 5=1 ∧ tailCell k R 22 5=1 ∧
      tailCell k R 23 5=2 ∧ tailLow k R 23 5=0 := by
    have cls := tail_terminal_classification (tailCell k R) (tailLow k R) (tailHigh k R) tr
    rcases cls with h0 | h2 | h5 | h7
    · exact ⟨h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2.1⟩
    · have bad : (0:Nat)=2 := a215.symm.trans h2.1
      cases bad
    · have bad : (0:Nat)=5 := a215.symm.trans h5.1
      cases bad
    · have bad : (0:Nat)=7 := a215.symm.trans h7.1
      cases bad
  rcases terminal with ⟨l215,a225,a235,l235⟩
  have support := trace_small_terminal_support (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (by omega) (Or.inl a225) (by omega)
  rcases support with ⟨a224,a234,a244,positive23,bound23⟩
  have uniform := returning_late_twenty_five_profile k R hk h hw
  have dCases : tailCell k R 24 4=1 ∨ tailCell k R 24 4=10 := by
    rcases uniform.2.2.2 with one | ten
    · exact Or.inl ((cap 24 4 (by decide)).trans one)
    · exact Or.inr ((cap 24 4 (by decide)).trans ten)
  have scan23 : (tailCell k R 23 4+tailLow k R 23 4)/10=0 :=
    (tr.low 23 4 (by decide)).symm.trans l235
  have pred := predecessor_zero_profile
    (tailCell k R 23 4) (tailCell k R 24 4) (tailLow k R 23 4)
    positive23 (tr.low_bound 23 4) scan23 a244 dCases
  have scan21 : (tailCell k R 21 4+tailLow k R 21 4)/10=1 :=
    (tr.low 21 4 (by decide)).symm.trans l215
  have bound21 : tailCell k R 21 4≤18 :=
    existingPhaseElevenCellBound (fullRow k R 21)
      (existingPhaseElevenEdge k R hk h 21).1 (2+(R 0).length+4)
  have crop : 5=1+
      ((tailCell k R 21 4+tailLow k R 21 4)%10+tailCell k R 21 4%10+tailLow k R 22 4)/10+
      ((tailCell k R 21 4+tailLow k R 21 4)%10+tailCell k R 21 4%10)%10 := by
    simpa only [pred.1,a225,a224] using a234
  have pairs := crop_zero_predecessor_profile
    (tailCell k R 21 4) (tailLow k R 21 4) (tailLow k R 22 4)
    bound21 (tr.low_bound 21 4) (tr.low_bound 22 4) scan21 crop
  refine ⟨?_,(cap 23 4 (by decide)).symm.trans pred.1,pred.2.1,
    (cap 24 4 (by decide)).symm.trans pred.2.2,uniform.1,uniform.2.1,uniform.2.2.1⟩
  rcases pairs with p12 | p16
  · exact Or.inl ⟨(cap 21 4 (by decide)).symm.trans p12.1,p12.2⟩
  · exact Or.inr ⟨(cap 21 4 (by decide)).symm.trans p16.1,p16.2⟩

/-- Terminal2 retains the two carry-one crop predecessors at penult22=9. -/
theorem returning_phase_twenty_one_last_two_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=2) :
    ((((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=12 ∧ tailLow k R 21 4=1) ∨
        (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=17 ∧ tailLow k R 21 4=0)) ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=10 ∧
      tailLow k R 23 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=1) ∨
     (((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=9 ∧ tailLow k R 21 4=1) ∨
        (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=14 ∧ tailLow k R 21 4=1)) ∧
      tailLow k R 22 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=15 ∧
      tailLow k R 23 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10)) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have a215 : tailCell k R 21 5=2 := (cap 21 5 (by decide)).trans last
  have terminal :
      tailLow k R 21 5=1 ∧ tailCell k R 22 5=5 ∧
      tailCell k R 23 5=6 ∧ tailLow k R 23 5=1 := by
    have cls := tail_terminal_classification (tailCell k R) (tailLow k R) (tailHigh k R) tr
    rcases cls with h0 | h2 | h5 | h7
    · have bad : (2:Nat)=0 := a215.symm.trans h0.1
      cases bad
    · exact ⟨h2.2.1,h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2.1⟩
    · have bad : (2:Nat)=5 := a215.symm.trans h5.1
      cases bad
    · have bad : (2:Nat)=7 := a215.symm.trans h7.1
      cases bad
  rcases terminal with ⟨l215,a225,a235,l235⟩
  have support := trace_small_terminal_support (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (by omega) (Or.inr a225) (by omega)
  rcases support with ⟨a224,a234,a244,positive23,bound23⟩
  have uniform := returning_late_twenty_five_profile k R hk h hw
  have dCases : tailCell k R 24 4=1 ∨ tailCell k R 24 4=10 := by
    rcases uniform.2.2.2 with one | ten
    · exact Or.inl ((cap 24 4 (by decide)).trans one)
    · exact Or.inr ((cap 24 4 (by decide)).trans ten)
  have scan23 : (tailCell k R 23 4+tailLow k R 23 4)/10=1 :=
    (tr.low 23 4 (by decide)).symm.trans l235
  have pred := predecessor_two_profile
    (tailCell k R 23 4) (tailCell k R 24 4) (tailLow k R 23 4)
    (by simpa only [a225,Nat.reduceAdd] using bound23)
    (tr.low_bound 23 4) scan23 a244 dCases
  have cCases : tailCell k R 23 4=10 ∨ tailCell k R 23 4=15 := by
    rcases pred with ten | fifteen
    · exact Or.inl ten.1
    · exact Or.inr fifteen.1
  have tenProfile (ten : tailCell k R 23 4=10) :
      tailLow k R 23 4=1 ∧ tailCell k R 24 4=1 := by
    rcases pred with good | bad
    · exact good.2
    · have impossible : (10:Nat)=15 := ten.symm.trans bad.1
      cases impossible
  have fifteenProfile (fifteen : tailCell k R 23 4=15) :
      tailLow k R 23 4=0 ∧ tailCell k R 24 4=10 := by
    rcases pred with bad | good
    · have impossible : (15:Nat)=10 := fifteen.symm.trans bad.1
      cases impossible
    · exact good.2
  have scan21 : (tailCell k R 21 4+tailLow k R 21 4)/10=1 :=
    (tr.low 21 4 (by decide)).symm.trans l215
  have bound21 : tailCell k R 21 4≤18 :=
    existingPhaseElevenCellBound (fullRow k R 21)
      (existingPhaseElevenEdge k R hk h 21).1 (2+(R 0).length+4)
  have crop : tailCell k R 23 4=5+
      ((tailCell k R 21 4+tailLow k R 21 4)%10+tailCell k R 21 4%10+tailLow k R 22 4)/10+
      ((tailCell k R 21 4+tailLow k R 21 4)%10+tailCell k R 21 4%10)%10 := by
    simpa only [a225,a224] using a234
  have pairs := crop_two_predecessor_profile
    (tailCell k R 21 4) (tailLow k R 21 4) (tailLow k R 22 4) (tailCell k R 23 4)
    bound21 (tr.low_bound 21 4) (tr.low_bound 22 4) scan21 crop cCases
  refine ⟨?_,uniform.1,uniform.2.1,uniform.2.2.1⟩
  rcases pairs with p12 | p17 | p9 | p14
  · have next := tenProfile p12.2.2
    exact Or.inl ⟨Or.inl ⟨(cap 21 4 (by decide)).symm.trans p12.1,p12.2.1⟩,
      (cap 23 4 (by decide)).symm.trans p12.2.2,next.1,
      (cap 24 4 (by decide)).symm.trans next.2⟩
  · have next := tenProfile p17.2.2
    exact Or.inl ⟨Or.inr ⟨(cap 21 4 (by decide)).symm.trans p17.1,p17.2.1⟩,
      (cap 23 4 (by decide)).symm.trans p17.2.2,next.1,
      (cap 24 4 (by decide)).symm.trans next.2⟩
  · have next := fifteenProfile p9.2.2.2
    exact Or.inr ⟨Or.inl ⟨(cap 21 4 (by decide)).symm.trans p9.1,p9.2.1⟩,
      p9.2.2.1,(cap 23 4 (by decide)).symm.trans p9.2.2.2,next.1,
      (cap 24 4 (by decide)).symm.trans next.2⟩
  · have next := fifteenProfile p14.2.2.2
    exact Or.inr ⟨Or.inr ⟨(cap 21 4 (by decide)).symm.trans p14.1,p14.2.1⟩,
      p14.2.2.1,(cap 23 4 (by decide)).symm.trans p14.2.2.2,next.1,
      (cap 24 4 (by decide)).symm.trans next.2⟩

/-- Every original return has one of eleven phase21 terminal pairs. -/
theorem returning_phase_twenty_one_terminal_pairs
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=0 ∧
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=12 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=16)) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=2 ∧
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=9 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=12 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=14 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=17)) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 ∧
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=4 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=6)) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=7 ∧
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∨
       NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=7)) := by
  have tr := actual_tail_trace k R hk h hw
  have cap := actual_tail_cap k R hw 21 5 (by decide)
  have cls := tail_terminal_classification (tailCell k R) (tailLow k R) (tailHigh k R) tr
  rcases cls with h0 | h2 | h5 | h7
  · have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=0 :=
      cap.symm.trans h0.1
    have profile := returning_phase_twenty_one_last_zero_profile k R hk h hw last
    refine Or.inl ⟨last,?_⟩
    rcases profile.1 with p12 | p16
    · exact Or.inl p12.1
    · exact Or.inr p16.1
  · have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=2 :=
      cap.symm.trans h2.1
    have profile := returning_phase_twenty_one_last_two_profile k R hk h hw last
    refine Or.inr (Or.inl ⟨last,?_⟩)
    rcases profile.1 with ten | fifteen
    · rcases ten.1 with p12 | p17
      · exact Or.inr (Or.inl p12.1)
      · exact Or.inr (Or.inr (Or.inr p17.1))
    · rcases fifteen.1 with p9 | p14
      · exact Or.inl p9.1
      · exact Or.inr (Or.inr (Or.inl p14.1))
  · have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 :=
      cap.symm.trans h5.1
    have profile := NeutralNineCap.EightBulkLateTwentySixResidual.returning_phase_twenty_one_last_five_residual
      k R hk h hw last
    exact Or.inr (Or.inr (Or.inl ⟨last,profile.1⟩))
  · have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=7 :=
      cap.symm.trans h7.1
    have profile := NeutralNineCap.EightBulkLateTwentySixSevenResidual.returning_phase_twenty_one_last_seven_residual
      k R hk h hw last
    exact Or.inr (Or.inr (Or.inr ⟨last,profile.1⟩))

#print axioms returning_phase_twenty_one_last_zero_profile
#print axioms returning_phase_twenty_one_last_two_profile
#print axioms returning_phase_twenty_one_terminal_pairs
end NeutralNineCap.EightBulkLateTwentyOneZeroTwoProfile

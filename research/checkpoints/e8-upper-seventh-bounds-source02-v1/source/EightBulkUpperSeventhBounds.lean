import P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile

/-! Conditional seventh-cell bounds for the fifth-ten upper tail.
The same positive304*k return and the supplied phase9 tail are retained.
The actual e=0/f=1 fourteen arm forces4<=p<=9, with boundary carries.
The actual e=0 eighteen arm forcesp<=8.
This source is UNCOMPILED. Its Seventh SOURCE02 provider is independently
reviewed but still awaiting actual native acceptance. No input map is
fabricated; the accepted Sixth profile is reused through that provider.
-/
namespace NeutralNineCap.EightBulkUpperSeventhBounds

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkPhaseNineSeventhProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "upperSeventhTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace))
macro "upperSeventhCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhCell))
macro "upperSeventhLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhLow))
macro "upperSeventhHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhHigh))
macro "upperActualSeventhTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.actual_seventh_trace))
macro "upperSeventhCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventh_cap))

macro "upperSeventhTraceLowBound" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "low_bound"))
macro "upperSeventhTraceHighBound" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "high_bound"))
macro "upperSeventhTraceLow" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "low"))
macro "upperSeventhTraceHigh" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "high"))
macro "upperSeventhTraceOddNine" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "odd9"))
macro "upperSeventhTraceEvenTen" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "even10"))

private theorem fourteen_zero_inlet_bounds
    (A L H : Nat → Nat → Nat) (tr : upperSeventhTrace A L H)
    (hq : A 9 1=14) (he : L 9 1=0) (hf : L 10 1=1) :
    (4≤A 9 0 ∧ A 9 0≤9) ∧
    (A 9 0=4 → L 9 0=1 ∨ L 10 0=1) ∧
    (A 9 0=9 → L 9 0=0 ∧ L 10 0=1) := by
  have low90 : L 9 1=(A 9 0+L 9 0)/10 := upperSeventhTraceLow tr 9 0 (by decide)
  have low100 : L 10 1=(A 10 0+L 10 0)/10 := upperSeventhTraceLow tr 10 0 (by decide)
  have l90 : L 9 0≤1 := upperSeventhTraceLowBound tr 9 0
  have l100 : L 10 0≤1 := upperSeventhTraceLowBound tr 10 0
  have high91 : H 9 1=(A 9 1+H 9 2)/10 := upperSeventhTraceHigh tr 9 1 (by decide)
  have h92 : H 9 2≤1 := upperSeventhTraceHighBound tr 9 2
  have h911 : H 9 1=1 := by omega
  have odd90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    upperSeventhTraceOddNine tr 0 (by decide)
  have pUpper : A 9 0≤9 := by omega
  have pLower : 4≤A 9 0 := by
    by_cases hs : A 9 0≤3
    · have m0 : (A 9 0+L 9 0)%10=A 9 0+L 9 0 :=
        Nat.mod_eq_of_lt (by omega)
      have m1 : (A 9 0+H 9 1)%10=A 9 0+1 := by
        rw [h911, Nat.mod_eq_of_lt (by omega)]
      have small : A 10 0≤8 := by omega
      omega
    · omega
  refine ⟨⟨pLower,pUpper⟩,?_,?_⟩
  · intro hp
    by_cases hl : L 9 0=1
    · exact Or.inl hl
    · apply Or.inr
      have hl0 : L 9 0=0 := by omega
      have p10 : A 10 0=9 := by
        simpa only [hp,hl0,h911] using odd90
      omega
  · intro hp
    have hl0 : L 9 0=0 := by omega
    have p10 : A 10 0=9 := by
      simpa only [hp,hl0,h911] using odd90
    exact ⟨hl0, by omega⟩

private theorem eighteen_zero_inlet_upper
    (A L H : Nat → Nat → Nat) (tr : upperSeventhTrace A L H)
    (hy : A 9 2=10) (hq : A 9 1=18)
    (he : L 9 1=0) (ht : L 11 2=1) :
    A 9 0≤8 := by
  have low90 : L 9 1=(A 9 0+L 9 0)/10 := upperSeventhTraceLow tr 9 0 (by decide)
  have l90 : L 9 0≤1 := upperSeventhTraceLowBound tr 9 0
  have pUpper : A 9 0≤9 := by omega
  by_cases hp : A 9 0=9
  · have lp0 : L 9 0=0 := by omega
    have high92 : H 9 2=(A 9 2+H 9 3)/10 := upperSeventhTraceHigh tr 9 2 (by decide)
    have h93 : H 9 3≤1 := upperSeventhTraceHighBound tr 9 3
    have h921 : H 9 2=1 := by omega
    have high91 : H 9 1=(A 9 1+H 9 2)/10 := upperSeventhTraceHigh tr 9 1 (by decide)
    have h911 : H 9 1=1 := by omega
    have low91 : L 9 2=(A 9 1+L 9 1)/10 := upperSeventhTraceLow tr 9 1 (by decide)
    have l921 : L 9 2=1 := by omega
    have odd90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
      upperSeventhTraceOddNine tr 0 (by decide)
    have p10 : A 10 0=9 := by
      simpa only [hp,lp0,h911] using odd90
    have odd91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
      upperSeventhTraceOddNine tr 1 (by decide)
    have q10 : A 10 1=17 := by
      simpa only [hq,he,h921] using odd91
    have odd92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
      upperSeventhTraceOddNine tr 2 (by decide)
    have y10 : A 10 2≤2 := by omega
    have high102 : H 10 2=(A 10 2+H 10 3)/10 := upperSeventhTraceHigh tr 10 2 (by decide)
    have h103 : H 10 3≤1 := upperSeventhTraceHighBound tr 10 3
    have h1020 : H 10 2=0 := by omega
    have high101 : H 10 1=(A 10 1+H 10 2)/10 := upperSeventhTraceHigh tr 10 1 (by decide)
    have h1011 : H 10 1=1 := by omega
    have even101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
      upperSeventhTraceEvenTen tr 1 (by decide) (by decide)
    have l101 : L 10 1≤1 := upperSeventhTraceLowBound tr 10 1
    have q11 : A 11 1≤8 := by omega
    have low111 : L 11 2=(A 11 1+L 11 1)/10 := upperSeventhTraceLow tr 11 1 (by decide)
    have l111 : L 11 1≤1 := upperSeventhTraceLowBound tr 11 1
    omega
  · omega

/-- The surviving fourteen arm restricts the actual seventh coefficient
and its phase9/phase10 inlet pair. The phase10 inlet is an explicit premise. -/
theorem returning_phase_nine_ten_fourteen_seventh_bounds
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hq : capCell k R 9 6=14)
    (hf : sixthLastLowAtTen k R=1) :
    (4≤capCell k R 9 7 ∧ capCell k R 9 7≤9) ∧
    (capCell k R 9 7=4 →
      seventhLastLowAtNine k R=1 ∨ seventhLastLowAtTen k R=1) ∧
    (capCell k R 9 7=9 →
      seventhLastLowAtNine k R=0 ∧ seventhLastLowAtTen k R=1) := by
  have accepted := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have selected := accepted.1 hy
  have he : sixthLastLowAtNine k R=0 := by
    rcases selected.1 with h13 | h14 | h18
    · omega
    · exact h14.2
    · omega
  let A := upperSeventhCell k R
  let L := upperSeventhLow k R
  let H := upperSeventhHigh k R
  have tr : upperSeventhTrace A L H := upperActualSeventhTrace k R hk h
  have cp : A 9 0=capCell k R 9 7 := upperSeventhCap k R hw 9 0 (by decide)
  have cq : A 9 1=capCell k R 9 6 := upperSeventhCap k R hw 9 1 (by decide)
  have idx1 : 1+(R 0).length+1=2+(R 0).length := by omega
  have le : L 9 1=sixthLastLowAtNine k R := by
    simp only [L,upperSeventhLow,sixthLastLowAtNine,idx1]
  have lf : L 10 1=sixthLastLowAtTen k R := by
    simp only [L,upperSeventhLow,sixthLastLowAtTen,idx1]
  have l0 : L 9 0=seventhLastLowAtNine k R := by rfl
  have m0 : L 10 0=seventhLastLowAtTen k R := by rfl
  have result := fourteen_zero_inlet_bounds A L H tr
    (cq.trans hq) (le.trans he) (lf.trans hf)
  simpa only [cp,l0,m0] using result

/-- In the eighteen arm, the actual zero phase9 inlet and the accepted
phase11 carry rule exclude seventh coefficient9 and every larger value. -/
theorem returning_phase_nine_ten_eighteen_seventh_le_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hq : capCell k R 9 6=18)
    (he : sixthLastLowAtNine k R=0) :
    capCell k R 9 7≤8 := by
  have accepted := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have selected := accepted.1 hy
  have ht : fifthLastLowAtEleven k R=1 :=
    selected.2 (Or.inr ⟨hq,he⟩)
  let A := upperSeventhCell k R
  let L := upperSeventhLow k R
  let H := upperSeventhHigh k R
  have tr : upperSeventhTrace A L H := upperActualSeventhTrace k R hk h
  have cp : A 9 0=capCell k R 9 7 := upperSeventhCap k R hw 9 0 (by decide)
  have cq : A 9 1=capCell k R 9 6 := upperSeventhCap k R hw 9 1 (by decide)
  have cy : A 9 2=capCell k R 9 5 := upperSeventhCap k R hw 9 2 (by decide)
  have idx1 : 1+(R 0).length+1=2+(R 0).length := by omega
  have idx2 : 1+(R 0).length+2=3+(R 0).length := by omega
  have le : L 9 1=sixthLastLowAtNine k R := by
    simp only [L,upperSeventhLow,sixthLastLowAtNine,idx1]
  have lt : L 11 2=fifthLastLowAtEleven k R := by
    simp only [L,upperSeventhLow,fifthLastLowAtEleven,idx2]
  have result := eighteen_zero_inlet_upper A L H tr
    (cy.trans hy) (cq.trans hq) (le.trans he) (lt.trans ht)
  simpa only [cp] using result

end NeutralNineCap.EightBulkUpperSeventhBounds

#print axioms NeutralNineCap.EightBulkUpperSeventhBounds.returning_phase_nine_ten_fourteen_seventh_bounds
#print axioms NeutralNineCap.EightBulkUpperSeventhBounds.returning_phase_nine_ten_eighteen_seventh_le_eight

import P196.NeutralNineCap.EightBulkEighteenInletRestriction

/-! Actual transport of the remaining phase9 fifth10 branches to one common
phase11 tail. The already proved Q13 phase12-carry restriction is reused.
This module supplies the original-row adapter for the separately owned
generic phase11 varying-fifth analysis. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTenCommonElevenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkThirteenLateCarry
open NeutralNineCap.EightBulkFourteenZeroInlet
open NeutralNineCap.EightBulkEighteenInletRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem surviving_pair_eleven_tail
    (A L H : Nat → Nat → Nat) (tr : existingC14EarlyTrace A L H)
    (start : A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (pair : (A 9 1=13 ∧ L 9 1=1) ∨ (A 9 1=18 ∧ L 9 1=0)) :
    A 11 2=9 ∧ A 11 3=6 ∧ A 11 4=6 ∧ A 11 5=2 ∧ A 11 6=5 := by
  rcases start with ⟨a92,a93,a94,a95,a96⟩
  have h97 : H 9 7=0 := (existingC14EarlyHighEnd tr) 9
  have h107 : H 10 7=1 := (existingC14EarlyHighEnd tr) 10
  have hi96 : H 9 6=0 := by
    simpa only [a96,h97] using (existingC14EarlyHighRule tr) 9 6 (by decide)
  have hi95 : H 9 5=1 := by
    simpa only [a95,hi96] using (existingC14EarlyHighRule tr) 9 5 (by decide)
  have hi94 : H 9 4=1 := by
    simpa only [a94,hi95] using (existingC14EarlyHighRule tr) 9 4 (by decide)
  have hi93 : H 9 3=0 := by
    simpa only [a93,hi94] using (existingC14EarlyHighRule tr) 9 3 (by decide)
  have hi92 : H 9 2=1 := by
    simpa only [a92,hi93] using (existingC14EarlyHighRule tr) 9 2 (by decide)
  have lo92 : L 9 2=1 := by
    rcases pair with ⟨a91,l91⟩ | ⟨a91,l91⟩
    · simpa only [a91,l91] using (existingC14EarlyLowRule tr) 9 1 (by decide)
    · simpa only [a91,l91] using (existingC14EarlyLowRule tr) 9 1 (by decide)
  have lo93 : L 9 3=1 := by
    simpa only [a92,lo92] using (existingC14EarlyLowRule tr) 9 2 (by decide)
  have lo94 : L 9 4=0 := by
    simpa only [a93,lo93] using (existingC14EarlyLowRule tr) 9 3 (by decide)
  have lo95 : L 9 5=1 := by
    simpa only [a94,lo94] using (existingC14EarlyLowRule tr) 9 4 (by decide)
  have lo96 : L 9 6=1 := by
    simpa only [a95,lo95] using (existingC14EarlyLowRule tr) 9 5 (by decide)
  have a102 : A 10 2=1 := by
    simpa only [a92,lo92,hi93] using (existingC14EarlyOddNine tr) 2 (by decide)
  have a103 : A 10 3=14 := by
    simpa only [a93,lo93,hi94] using (existingC14EarlyOddNine tr) 3 (by decide)
  have a104 : A 10 4=1 := by
    simpa only [a94,lo94,hi95] using (existingC14EarlyOddNine tr) 4 (by decide)
  have a105 : A 10 5=1 := by
    simpa only [a95,lo95,hi96] using (existingC14EarlyOddNine tr) 5 (by decide)
  have a106 : A 10 6=13 := by
    simpa only [a96,lo96,h97] using (existingC14EarlyOddNine tr) 6 (by decide)
  have hi106 : H 10 6=1 := by
    simpa only [a106,h107] using (existingC14EarlyHighRule tr) 10 6 (by decide)
  have hi105 : H 10 5=0 := by
    simpa only [a105,hi106] using (existingC14EarlyHighRule tr) 10 5 (by decide)
  have hi104 : H 10 4=0 := by
    simpa only [a104,hi105] using (existingC14EarlyHighRule tr) 10 4 (by decide)
  have hi103 : H 10 3=1 := by
    simpa only [a103,hi104] using (existingC14EarlyHighRule tr) 10 3 (by decide)
  have hi102 : H 10 2=0 := by
    simpa only [a102,hi103] using (existingC14EarlyHighRule tr) 10 2 (by decide)
  have first : (A 10 1=8 ∧ L 10 2=0) ∨ (A 10 1=17 ∧ L 10 2=1) := by
    rcases pair with ⟨a91,l91⟩ | ⟨a91,l91⟩
    · have a101 : A 10 1=8 := by
        simpa only [a91,l91,hi92] using (existingC14EarlyOddNine tr) 1 (by decide)
      have hh := (existingC14EarlyLowRule tr) 10 1 (by decide)
      have hb := (existingC14EarlyLowBound tr) 10 1
      simp only [a101,Nat.reduceAdd] at hh
      exact Or.inl ⟨a101,by omega⟩
    · have a101 : A 10 1=17 := by
        simpa only [a91,l91,hi92] using (existingC14EarlyOddNine tr) 1 (by decide)
      have hh := (existingC14EarlyLowRule tr) 10 1 (by decide)
      have hb := (existingC14EarlyLowBound tr) 10 1
      simp only [a101,Nat.reduceAdd] at hh
      exact Or.inr ⟨a101,by omega⟩
  have lo103 : L 10 3=0 := by
    have hh := (existingC14EarlyLowRule tr) 10 2 (by decide)
    have hb := (existingC14EarlyLowBound tr) 10 2
    simp only [a102,Nat.reduceAdd] at hh
    omega
  have lo104 : L 10 4=1 := by
    simpa only [a103,lo103] using (existingC14EarlyLowRule tr) 10 3 (by decide)
  have lo105 : L 10 5=0 := by
    simpa only [a104,lo104] using (existingC14EarlyLowRule tr) 10 4 (by decide)
  have lo106 : L 10 6=0 := by
    simpa only [a105,lo105] using (existingC14EarlyLowRule tr) 10 5 (by decide)
  have a112 : A 11 2=9 := by
    rcases first with ⟨a101,lo102⟩ | ⟨a101,lo102⟩
    · simpa only [a102,lo102,a101,hi102] using
        (existingC14EarlyEvenTen tr) 2 (by decide) (by decide)
    · simpa only [a102,lo102,a101,hi102] using
        (existingC14EarlyEvenTen tr) 2 (by decide) (by decide)
  have a113 : A 11 3=6 := by
    simpa only [a103,lo103,a102,hi103] using (existingC14EarlyEvenTen tr) 3 (by decide) (by decide)
  have a114 : A 11 4=6 := by
    simpa only [a104,lo104,a103,hi104] using (existingC14EarlyEvenTen tr) 4 (by decide) (by decide)
  have a115 : A 11 5=2 := by
    simpa only [a105,lo105,a104,hi105] using (existingC14EarlyEvenTen tr) 5 (by decide) (by decide)
  have a116 : A 11 6=5 := by
    simpa only [a106,lo106,a105,hi106] using (existingC14EarlyEvenTen tr) 6 (by decide) (by decide)
  exact ⟨a112,a113,a114,a115,a116⟩

/-- The same complete positive return with phase9 fifth10 has one actual
phase11 tail and its two actual entering fifth carries. No inlet premise
is supplied: the surviving phase9 pair is derived from the C18 profile. -/
theorem returning_phase_nine_ten_common_eleven_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    capCell k R 11 5=9 ∧ capCell k R 11 4=6 ∧
    capCell k R 11 3=6 ∧ capCell k R 11 2=2 ∧ capCell k R 11 1=5 ∧
    fifthLastLowAtEleven k R=1 ∧ fifthLastLowAtTwelve k R=0 := by
  have profile := returning_phase_nine_ten_sixth_profile k R hk h hw ha hb hc hd hy
  let A := existingC14EarlyCell k R
  let L := existingC14EarlyLow k R
  let H := existingC14EarlyHigh k R
  have tr : existingC14EarlyTrace A L H := existingC14ActualEarly k R hk h
  have index1 : 1+(R 0).length+1=2+(R 0).length :=
    Nat.add_right_comm 1 (R 0).length 1
  have start : A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6 :=
    ⟨(existingC14EarlyCap k R hw 9 2 (by decide)).trans hy,
     (existingC14EarlyCap k R hw 9 3 (by decide)).trans ha,
     (existingC14EarlyCap k R hw 9 4 (by decide)).trans hb,
     (existingC14EarlyCap k R hw 9 5 (by decide)).trans hc,
     (existingC14EarlyCap k R hw 9 6 (by decide)).trans hd⟩
  have pair : (A 9 1=13 ∧ L 9 1=1) ∨ (A 9 1=18 ∧ L 9 1=0) := by
    rcases profile with ⟨hq,he⟩ | ⟨hq,he⟩
    · apply Or.inl
      refine ⟨(existingC14EarlyCap k R hw 9 1 (by decide)).trans hq,?_⟩
      change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn
        (1+(R 0).length+1)=1
      simpa only [index1,sixthLastLowAtNine] using he
    · apply Or.inr
      refine ⟨(existingC14EarlyCap k R hw 9 1 (by decide)).trans hq,?_⟩
      change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn
        (1+(R 0).length+1)=0
      simpa only [index1,sixthLastLowAtNine] using he
  have tail := surviving_pair_eleven_tail A L H tr start pair
  have y11 : capCell k R 11 5=9 :=
    (existingC14EarlyCap k R hw 11 2 (by decide)).symm.trans tail.1
  have a11 : capCell k R 11 4=6 :=
    (existingC14EarlyCap k R hw 11 3 (by decide)).symm.trans tail.2.1
  have b11 : capCell k R 11 3=6 :=
    (existingC14EarlyCap k R hw 11 4 (by decide)).symm.trans tail.2.2.1
  have c11 : capCell k R 11 2=2 :=
    (existingC14EarlyCap k R hw 11 5 (by decide)).symm.trans tail.2.2.2.1
  have d11 : capCell k R 11 1=5 :=
    (existingC14EarlyCap k R hw 11 6 (by decide)).symm.trans tail.2.2.2.2
  have upper := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have inlet11 : fifthLastLowAtEleven k R=1 := (upper.1 hy).2 (by
    rcases profile with h13 | h18
    · exact Or.inl h13.1
    · exact Or.inr h18)
  have inlet12 : fifthLastLowAtTwelve k R=0 :=
    returning_phase_eleven_nine_fifth_low_twelve_zero k R hk h
      (Nat.le_trans (by decide : 5≤7) hw) y11 a11 b11 c11 d11 inlet11
  exact ⟨y11,a11,b11,c11,d11,inlet11,inlet12⟩

#print axioms returning_phase_nine_ten_common_eleven_tail
end NeutralNineCap.EightBulkTenCommonElevenTail

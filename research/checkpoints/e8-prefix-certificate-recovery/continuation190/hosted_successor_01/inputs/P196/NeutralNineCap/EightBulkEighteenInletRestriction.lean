import P196.NeutralNineCap.EightBulkFourteenZeroInlet

/-! A direct consequence of the new phase11 tail obstruction:
the phase9 sixth18/entering-low1 branch reaches that same forbidden tail.
Source-only consumer; C14 provider and this consumer need native acceptance. -/
namespace NeutralNineCap.EightBulkEighteenInletRestriction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkFourteenZeroInlet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem eighteen_early_exact
    (A L H : Nat → Nat → Nat) (tr : existingC14EarlyTrace A L H)
    (start : A 9 1=18 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=1) :
    (A 10 1=18 ∧ A 10 2=1 ∧ A 10 3=14 ∧
      A 10 4=1 ∧ A 10 5=1 ∧ A 10 6=13) ∧
    (H 10 1=1 ∧ H 10 2=0 ∧ H 10 3=1 ∧
      H 10 4=0 ∧ H 10 5=0 ∧ H 10 6=1) ∧ H 9 1=1 := by
  rcases start with ⟨a91,a92,a93,a94,a95,a96⟩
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
  have hi91 : H 9 1=1 := by
    simpa only [a91,hi92] using (existingC14EarlyHighRule tr) 9 1 (by decide)
  have lo92 : L 9 2=1 := by
    simpa only [a91,he] using (existingC14EarlyLowRule tr) 9 1 (by decide)
  have lo93 : L 9 3=1 := by
    simpa only [a92,lo92] using (existingC14EarlyLowRule tr) 9 2 (by decide)
  have lo94 : L 9 4=0 := by
    simpa only [a93,lo93] using (existingC14EarlyLowRule tr) 9 3 (by decide)
  have lo95 : L 9 5=1 := by
    simpa only [a94,lo94] using (existingC14EarlyLowRule tr) 9 4 (by decide)
  have lo96 : L 9 6=1 := by
    simpa only [a95,lo95] using (existingC14EarlyLowRule tr) 9 5 (by decide)
  have a101 : A 10 1=18 := by
    simpa only [a91,he,hi92] using (existingC14EarlyOddNine tr) 1 (by decide)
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
  have hi101 : H 10 1=1 := by
    simpa only [a101,hi102] using (existingC14EarlyHighRule tr) 10 1 (by decide)
  exact ⟨⟨a101,a102,a103,a104,a105,a106⟩,
    ⟨hi101,hi102,hi103,hi104,hi105,hi106⟩,hi91⟩

private theorem eighteen_eleven_tail
    (A L H : Nat → Nat → Nat) (tr : existingC14EarlyTrace A L H)
    (start : A 9 1=18 ∧ A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=1) :
    A 11 2=10 ∧ A 11 3=6 ∧ A 11 4=6 ∧ A 11 5=2 ∧ A 11 6=5 := by
  have early := eighteen_early_exact A L H tr start he
  rcases early with ⟨⟨a101,a102,a103,a104,a105,a106⟩,
    ⟨hi101,hi102,hi103,hi104,hi105,hi106⟩,hi91⟩
  have lo102 : L 10 2=1 := by
    have hh := (existingC14EarlyLowRule tr) 10 1 (by decide)
    have hb := (existingC14EarlyLowBound tr) 10 1
    simp only [a101,Nat.reduceAdd] at hh
    omega
  have lo103 : L 10 3=0 := by simpa only [a102,lo102] using (existingC14EarlyLowRule tr) 10 2 (by decide)
  have lo104 : L 10 4=1 := by simpa only [a103,lo103] using (existingC14EarlyLowRule tr) 10 3 (by decide)
  have lo105 : L 10 5=0 := by simpa only [a104,lo104] using (existingC14EarlyLowRule tr) 10 4 (by decide)
  have lo106 : L 10 6=0 := by simpa only [a105,lo105] using (existingC14EarlyLowRule tr) 10 5 (by decide)
  have a112 : A 11 2=10 := by simpa only [a102,lo102,a101,hi102] using (existingC14EarlyEvenTen tr) 2 (by decide) (by decide)
  have a113 : A 11 3=6 := by simpa only [a103,lo103,a102,hi103] using (existingC14EarlyEvenTen tr) 3 (by decide) (by decide)
  have a114 : A 11 4=6 := by simpa only [a104,lo104,a103,hi104] using (existingC14EarlyEvenTen tr) 4 (by decide) (by decide)
  have a115 : A 11 5=2 := by simpa only [a105,lo105,a104,hi105] using (existingC14EarlyEvenTen tr) 5 (by decide) (by decide)
  have a116 : A 11 6=5 := by simpa only [a106,lo106,a105,hi106] using (existingC14EarlyEvenTen tr) 6 (by decide) (by decide)
  exact ⟨a112,a113,a114,a115,a116⟩

theorem returning_phase_nine_eighteen_inlet_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (he : sixthLastLowAtNine k R=1) : False := by
  let A := existingC14EarlyCell k R
  let L := existingC14EarlyLow k R
  let H := existingC14EarlyHigh k R
  have tr : existingC14EarlyTrace A L H := existingC14ActualEarly k R hk h
  have index1 : 1+(R 0).length+1=2+(R 0).length := Nat.add_right_comm 1 (R 0).length 1
  have start : A 9 1=18 ∧ A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6 :=
    ⟨(existingC14EarlyCap k R hw 9 1 (by decide)).trans hq,
     (existingC14EarlyCap k R hw 9 2 (by decide)).trans hy,
     (existingC14EarlyCap k R hw 9 3 (by decide)).trans ha,
     (existingC14EarlyCap k R hw 9 4 (by decide)).trans hb,
     (existingC14EarlyCap k R hw 9 5 (by decide)).trans hc,
     (existingC14EarlyCap k R hw 9 6 (by decide)).trans hd⟩
  have e1 : L 9 1=1 := by
    change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length+1)=1
    simpa only [index1,sixthLastLowAtNine] using he
  have tail := eighteen_eleven_tail A L H tr start e1
  exact returning_phase_eleven_ten_six_tail_impossible k R hk h
    (Nat.le_trans (by decide : 5≤7) hw)
    ((existingC14EarlyCap k R hw 11 2 (by decide)).symm.trans tail.1)
    ((existingC14EarlyCap k R hw 11 3 (by decide)).symm.trans tail.2.1)
    ((existingC14EarlyCap k R hw 11 4 (by decide)).symm.trans tail.2.2.1)
    ((existingC14EarlyCap k R hw 11 5 (by decide)).symm.trans tail.2.2.2.1)
    ((existingC14EarlyCap k R hw 11 6 (by decide)).symm.trans tail.2.2.2.2)

/-- The original fifth10 branch retains only sixth13/low1 or sixth18/low0.
Both exclusions retain the same positive return and its actual prefix scans. -/
theorem returning_phase_nine_ten_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    (capCell k R 9 6=13 ∧ sixthLastLowAtNine k R=1) ∨
    (capCell k R 9 6=18 ∧ sixthLastLowAtNine k R=0) := by
  have profile := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  rcases (profile.1 hy).1 with h13 | ⟨h14,_⟩ | h18
  · exact Or.inl h13
  · exact False.elim (returning_phase_nine_fourteen_impossible
      k R hk h hw ha hb hc hd hy h14)
  · have bound : sixthLastLowAtNine k R≤1 :=
      existingPhaseElevenLowBound (fullRow k R 9) (existingPhaseElevenEdge k R hk h 9).1
        (rightFrameAt 9).lowIn (2+(R 0).length) (low_in_le 9)
    rcases existingCarry06BitCases (sixthLastLowAtNine k R) bound with he | he
    · exact Or.inr ⟨h18,he⟩
    · exact False.elim (returning_phase_nine_eighteen_inlet_one_impossible
        k R hk h hw ha hb hc hd hy h18 he)

#print axioms returning_phase_nine_eighteen_inlet_one_impossible
#print axioms returning_phase_nine_ten_sixth_profile
end NeutralNineCap.EightBulkEighteenInletRestriction

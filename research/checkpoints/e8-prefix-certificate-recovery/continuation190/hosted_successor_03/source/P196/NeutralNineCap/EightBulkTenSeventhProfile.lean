import P196.NeutralNineCap.EightBulkTenCommonElevenTail
import P196.NeutralNineCap.EightBulkThirteenZeroCropProfile

/-! Actual seventh-column pullback from the surviving phase9 fifth10 branch.
This combines the exact same-return early trace with the separate phase11
sixth10/12 profile. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTenSeventhProfile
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
open NeutralNineCap.EightBulkTenCommonElevenTail
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSeventhColumnHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

private theorem small_digit_pairs
    (a e C f s Z : Nat) (ha : a≤8) (he : e≤1) (hf : f≤1)
    (image : C=2*a+e+1) (next : s=(C+f)/10)
    (output : Z=(8+s)%10+C%10 ∨ Z=(17+s)%10+(C+1)%10)
    (values : Z=10 ∨ Z=12) :
    (a=0 ∧ e=1) ∨ (a=1 ∧ e=1) ∨ (a=5 ∧ e=0) ∨ (a=6 ∧ e=0) := by
  have cb : C≤18 := by omega
  have sb : s≤1 := by omega
  by_cases small : C<10
  · by_cases nine : C=9
    · exfalso
      rcases output with o | o <;> rcases values with v | v <;> omega
    · have c8 : C≤8 := by omega
      have sz : s=0 := by omega
      have linear : Z=8+C := by
        rcases output with o | o <;> omega
      rcases values with v | v
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have so : s=1 := by omega
    have linear : Z+1=C := by
      rcases output with o | o <;> omega
    rcases values with v | v
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

private theorem thirteen_seventh_pairs
    (p e C f s Z : Nat) (hp : p≤18) (he : e≤1) (hf : f≤1)
    (carry : (p+e)/10=1)
    (image : C=(p+e)%10+(p+1)%10)
    (next : s=(C+f)/10) (output : Z=(8+s)%10+C%10)
    (values : Z=10 ∨ Z=12) :
    (p=10 ∧ e=1) ∨ (p=11 ∧ e=1) ∨ (p=15 ∧ e=0) ∨ (p=16 ∧ e=0) := by
  have lower : 9≤p := by omega
  by_cases nine : p=9
  · have eo : e=1 := by omega
    have cz : C=0 := by omega
    have sz : s=0 := by omega
    exfalso
    rcases values with v | v <;> omega
  · have ten : 10≤p := by omega
    have digit : p-10≤8 := by omega
    have image' : C=2*(p-10)+e+1 := by omega
    have pairs := small_digit_pairs (p-10) e C f s Z digit he hf
      image' next (Or.inl output) values
    rcases pairs with p0 | p1 | p5 | p6
    · exact Or.inl ⟨by omega,p0.2⟩
    · exact Or.inr (Or.inl ⟨by omega,p1.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,p5.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,p6.2⟩))

private theorem eighteen_seventh_pairs
    (p e C f s Z : Nat) (hp : p≤18) (he : e≤1) (hf : f≤1)
    (carry : (p+e)/10=0)
    (image : C=(p+e)%10+(p+1)%10)
    (next : s=(C+f)/10) (output : Z=(17+s)%10+(C+1)%10)
    (values : Z=10 ∨ Z=12) :
    (p=0 ∧ e=1) ∨ (p=1 ∧ e=1) ∨ (p=5 ∧ e=0) ∨ (p=6 ∧ e=0) := by
  have upper : p≤9 := by omega
  by_cases nine : p=9
  · have ez : e=0 := by omega
    have cn : C=9 := by omega
    have sb : s≤1 := by omega
    exfalso
    rcases values with v | v <;> omega
  · have digit : p≤8 := by omega
    have image' : C=2*p+e+1 := by omega
    exact small_digit_pairs p e C f s Z digit he hf
      image' next (Or.inr output) values


private theorem seventh_trace_pairs
    (A L H : Nat → Nat → Nat) (tr : existingC14EarlyTrace A L H)
    (hH : ∀ u i, H u i≤1)
    (a92 : A 9 2=10) (a93 : A 9 3=6)
    (pair : (A 9 1=13 ∧ L 9 1=1) ∨ (A 9 1=18 ∧ L 9 1=0))
    (values : A 11 1=10 ∨ A 11 1=12) :
    (A 9 1=13 ∧ L 9 1=1 ∧
      ((A 9 0=10 ∧ L 9 0=1) ∨ (A 9 0=11 ∧ L 9 0=1) ∨
       (A 9 0=15 ∧ L 9 0=0) ∨ (A 9 0=16 ∧ L 9 0=0))) ∨
    (A 9 1=18 ∧ L 9 1=0 ∧
      ((A 9 0=0 ∧ L 9 0=1) ∨ (A 9 0=1 ∧ L 9 0=1) ∨
       (A 9 0=5 ∧ L 9 0=0) ∨ (A 9 0=6 ∧ L 9 0=0))) := by
  have hi93 : H 9 3=0 := by
    have hh := (existingC14EarlyHighRule tr) 9 3 (by decide)
    have hb := hH 9 4
    simp only [a93,Nat.reduceAdd] at hh
    omega
  have hi92 : H 9 2=1 := by
    simpa only [a92,hi93] using (existingC14EarlyHighRule tr) 9 2 (by decide)
  have lo92 : L 9 2=1 := by
    rcases pair with ⟨a91,l91⟩ | ⟨a91,l91⟩
    · simpa only [a91,l91] using (existingC14EarlyLowRule tr) 9 1 (by decide)
    · simpa only [a91,l91] using (existingC14EarlyLowRule tr) 9 1 (by decide)
  have a102 : A 10 2=1 := by
    simpa only [a92,lo92,hi93] using (existingC14EarlyOddNine tr) 2 (by decide)
  have hi102 : H 10 2=0 := by
    have hh := (existingC14EarlyHighRule tr) 10 2 (by decide)
    have hb := hH 10 3
    simp only [a102,Nat.reduceAdd] at hh
    omega
  have next : L 10 1=(A 10 0+L 10 0)/10 := by
    simpa only [Nat.reduceAdd] using (existingC14EarlyLowRule tr) 10 0 (by decide)
  rcases pair with ⟨a91,l91⟩ | ⟨a91,l91⟩
  · have hi91 : H 9 1=1 := by
      simpa only [a91,hi92] using (existingC14EarlyHighRule tr) 9 1 (by decide)
    have a101 : A 10 1=8 := by
      simpa only [a91,l91,hi92] using (existingC14EarlyOddNine tr) 1 (by decide)
    have hi101 : H 10 1=0 := by
      simpa only [a101,hi102] using (existingC14EarlyHighRule tr) 10 1 (by decide)
    have image : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
      simpa only [Nat.reduceAdd,hi91] using (existingC14EarlyOddNine tr) 0 (by decide)
    have carry : (A 9 0+L 9 0)/10=1 :=
      ((existingC14EarlyLowRule tr) 9 0 (by decide)).symm.trans l91
    have output : A 11 1=(8+L 10 1)%10+A 10 0%10 := by
      simpa only [a101,hi101,Nat.reduceSub,Nat.add_zero] using
        (existingC14EarlyEvenTen tr) 1 (by decide) (by decide)
    have pairs := thirteen_seventh_pairs (A 9 0) (L 9 0) (A 10 0)
      (L 10 0) (L 10 1) (A 11 1) ((existingC14EarlyCoeffBound tr) 9 0)
      ((existingC14EarlyLowBound tr) 9 0) ((existingC14EarlyLowBound tr) 10 0) carry image next output values
    exact Or.inl ⟨a91,l91,pairs⟩
  · have hi91 : H 9 1=1 := by
      simpa only [a91,hi92] using (existingC14EarlyHighRule tr) 9 1 (by decide)
    have a101 : A 10 1=17 := by
      simpa only [a91,l91,hi92] using (existingC14EarlyOddNine tr) 1 (by decide)
    have hi101 : H 10 1=1 := by
      simpa only [a101,hi102] using (existingC14EarlyHighRule tr) 10 1 (by decide)
    have image : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
      simpa only [Nat.reduceAdd,hi91] using (existingC14EarlyOddNine tr) 0 (by decide)
    have carry : (A 9 0+L 9 0)/10=0 :=
      ((existingC14EarlyLowRule tr) 9 0 (by decide)).symm.trans l91
    have output : A 11 1=(17+L 10 1)%10+(A 10 0+1)%10 := by
      simpa only [a101,hi101,Nat.reduceSub] using
        (existingC14EarlyEvenTen tr) 1 (by decide) (by decide)
    have pairs := eighteen_seventh_pairs (A 9 0) (L 9 0) (A 10 0)
      (L 10 0) (L 10 1) (A 11 1) ((existingC14EarlyCoeffBound tr) 9 0)
      ((existingC14EarlyLowBound tr) 9 0) ((existingC14EarlyLowBound tr) 10 0) carry image next output values
    exact Or.inr ⟨a91,l91,pairs⟩


/-- The original phase9 fifth10 branch has only eight correlated
seventh-coefficient/incoming-low pairs. All carries belong to the same
positive return, and no entering-carry premise is supplied. -/
theorem returning_phase_nine_ten_seventh_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    (capCell k R 9 6=13 ∧ sixthLastLowAtNine k R=1 ∧
      ((capCell k R 9 7=10 ∧ seventhLastLowAtNineQ13 k R=1) ∨
       (capCell k R 9 7=11 ∧ seventhLastLowAtNineQ13 k R=1) ∨
       (capCell k R 9 7=15 ∧ seventhLastLowAtNineQ13 k R=0) ∨
       (capCell k R 9 7=16 ∧ seventhLastLowAtNineQ13 k R=0))) ∨
    (capCell k R 9 6=18 ∧ sixthLastLowAtNine k R=0 ∧
      ((capCell k R 9 7=0 ∧ seventhLastLowAtNineQ13 k R=1) ∨
       (capCell k R 9 7=1 ∧ seventhLastLowAtNineQ13 k R=1) ∨
       (capCell k R 9 7=5 ∧ seventhLastLowAtNineQ13 k R=0) ∨
       (capCell k R 9 7=6 ∧ seventhLastLowAtNineQ13 k R=0))) := by
  have profile := returning_phase_nine_ten_sixth_profile k R hk h hw ha hb hc hd hy
  have tail := returning_phase_nine_ten_common_eleven_tail k R hk h hw ha hb hc hd hy
  rcases tail with ⟨t1,t2,t3,t4,t5,inlet11,inlet12⟩
  have strong := NeutralNineCap.EightBulkThirteenZeroCropProfile.returning_phase_eleven_nine_sixth_ten_twelve_profile
    k R hk h (Nat.le_trans (by decide : 6≤7) hw) t1 t2 t3 t4 t5 inlet11
  have zvalues : capCell k R 11 6=10 ∨ capCell k R 11 6=12 := by
    rcases strong.1 with p10 | p11 | p15
    · exact Or.inl p10.1
    · exact Or.inl p11.1
    · exact Or.inr p15.1
  let A := existingC14EarlyCell k R
  let L := existingC14EarlyLow k R
  let H := existingC14EarlyHigh k R
  have tr : existingC14EarlyTrace A L H := existingC14ActualEarly k R hk h
  have highBound (u i : Nat) : H u i≤1 := by
    change highAt (fullRow k R u) (rightFrameAt u).highIn (1+(R 0).length+i)≤1
    exact existingSeventhColumnHighBound (fullRow k R u)
      (existingPhaseElevenEdge k R hk h u).1 (rightFrameAt u).highIn
      (1+(R 0).length+i)
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
  have cap0 : A 9 0=capCell k R 9 7 :=
    existingC14EarlyCap k R hw 9 0 (by decide)
  have cap1 : A 9 1=capCell k R 9 6 :=
    existingC14EarlyCap k R hw 9 1 (by decide)
  have low0 : L 9 0=seventhLastLowAtNineQ13 k R := rfl
  have index1 : 1+(R 0).length+1=2+(R 0).length :=
    Nat.add_right_comm 1 (R 0).length 1
  have low1 : L 9 1=sixthLastLowAtNine k R := by
    change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn
      (1+(R 0).length+1)=lowAt (fullRow k R 9) (rightFrameAt 9).lowIn
      (2+(R 0).length)
    rw [index1]
  have pair : (A 9 1=13 ∧ L 9 1=1) ∨ (A 9 1=18 ∧ L 9 1=0) := by
    simpa only [cap1,low1] using profile
  have values : A 11 1=10 ∨ A 11 1=12 := by
    have cap : A 11 1=capCell k R 11 6 :=
      existingC14EarlyCap k R hw 11 1 (by decide)
    simpa only [cap] using zvalues
  have a92 : A 9 2=10 :=
    (existingC14EarlyCap k R hw 9 2 (by decide)).trans hy
  have a93 : A 9 3=6 :=
    (existingC14EarlyCap k R hw 9 3 (by decide)).trans ha
  have result := seventh_trace_pairs A L H tr highBound a92 a93 pair values
  simpa only [cap0,cap1,low0,low1] using result

#print axioms returning_phase_nine_ten_seventh_profile
end NeutralNineCap.EightBulkTenSeventhProfile

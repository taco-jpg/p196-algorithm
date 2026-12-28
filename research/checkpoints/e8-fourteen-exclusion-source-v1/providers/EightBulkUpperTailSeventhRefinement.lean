import P196.NeutralNineCap.EightBulkUpperTailTenRefinement
import P196.NeutralNineCap.EightBulkUpperSeventhBounds

/-! Necessary correlated seventh-cell profile for the same actual return.
The supplied phase-nine suffix, positive 304*k period, and width bound remain.
The sixth/carry profile supplies the two inlet hypotheses required by the
conditional upper-seventh bounds. No scalar enumeration or new trace is used.
SOURCE_ONLY_UNCOMPILED: UpperTail, Seventh SOURCE02 and UpperSeventh SOURCE02
are explicit pending providers. No combined accepted runtime map is claimed. -/
namespace NeutralNineCap.EightBulkUpperTailSeventhRefinement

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

/-- q is the sixth-last phase-nine cell; p is the seventh-last.
e,f,t are sixthLow9, sixthLow10, fifthLow11; l,m are seventhLow9/10.
All parameters retain the exact same actual return in the public endpoint. -/
def TenSeventhProfile (q p e f t l m : Nat) : Prop :=
  (q=13 ∧ e=1 ∧ t=1 ∧ 10≤p) ∨
  (q=14 ∧ e=0 ∧ f=1 ∧ (4≤p ∧ p≤9) ∧
    (p=4 → l=1 ∨ m=1) ∧ (p=9 → l=0 ∧ m=1)) ∨
  (q=18 ∧ e=0 ∧ t=1 ∧ p≤8)

/-- The three sixth-cell arms retain their actual carry correlations. -/
theorem returning_phase_nine_ten_seventh_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    TenSeventhProfile
      (capCell k R 9 6) (capCell k R 9 7)
      (sixthLastLowAtNine k R) (sixthLastLowAtTen k R)
      (fifthLastLowAtEleven k R)
      (seventhLastLowAtNine k R) (seventhLastLowAtTen k R) := by
  have hw6 : 6≤(R 0).length := by omega
  have refined :=
    EightBulkUpperTailTenRefinement.returning_phase_nine_ten_sixth_refined
      k R hk h hw6 ha hb hc hd hy
  unfold TenSeventhProfile
  rcases refined with h13 | h14 | h18
  · rcases h13 with ⟨hq,he,ht⟩
    have hp :=
      EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten
        k R hk h hw ha hb hc hd hy hq
    exact Or.inl ⟨hq,he,ht,hp⟩
  · rcases h14 with ⟨hq,he,hf⟩
    have bounds :=
      EightBulkUpperSeventhBounds.returning_phase_nine_ten_fourteen_seventh_bounds
        k R hk h hw ha hb hc hd hy hq hf
    exact Or.inr (Or.inl ⟨hq,he,hf,bounds.1,bounds.2.1,bounds.2.2⟩)
  · rcases h18 with ⟨hq,he,ht⟩
    have hp :=
      EightBulkUpperSeventhBounds.returning_phase_nine_ten_eighteen_seventh_le_eight
        k R hk h hw ha hb hc hd hy hq he
    exact Or.inr (Or.inr ⟨hq,he,ht,hp⟩)

/-- Seventh value nine selects the fourteen arm and fixes both boundary bits. -/
theorem returning_phase_nine_ten_seventh_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hp : capCell k R 9 7=9) :
    capCell k R 9 6=14 ∧
      sixthLastLowAtNine k R=0 ∧ sixthLastLowAtTen k R=1 ∧
      seventhLastLowAtNine k R=0 ∧ seventhLastLowAtTen k R=1 := by
  have profile := returning_phase_nine_ten_seventh_profile
    k R hk h hw ha hb hc hd hy
  unfold TenSeventhProfile at profile
  rcases profile with h13 | h14 | h18
  · rcases h13 with ⟨_,_,_,large⟩
    omega
  · rcases h14 with ⟨hq,he,hf,_,_,atNine⟩
    obtain ⟨hl,hm⟩ := atNine hp
    exact ⟨hq,he,hf,hl,hm⟩
  · rcases h18 with ⟨_,_,_,small⟩
    omega

/-- A seventh value at least ten selects the thirteen arm. -/
theorem returning_phase_nine_ten_seventh_ge_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hp : 10≤capCell k R 9 7) :
    capCell k R 9 6=13 ∧
      sixthLastLowAtNine k R=1 ∧ fifthLastLowAtEleven k R=1 := by
  have profile := returning_phase_nine_ten_seventh_profile
    k R hk h hw ha hb hc hd hy
  unfold TenSeventhProfile at profile
  rcases profile with h13 | h14 | h18
  · rcases h13 with ⟨hq,he,ht,_⟩
    exact ⟨hq,he,ht⟩
  · rcases h14 with ⟨_,_,_,bounds,_,_⟩
    have upper := bounds.2
    omega
  · rcases h18 with ⟨_,_,_,upper⟩
    omega

/-- A seventh value at most three selects the eighteen arm. -/
theorem returning_phase_nine_ten_seventh_le_three
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hp : capCell k R 9 7≤3) :
    capCell k R 9 6=18 ∧
      sixthLastLowAtNine k R=0 ∧ fifthLastLowAtEleven k R=1 := by
  have profile := returning_phase_nine_ten_seventh_profile
    k R hk h hw ha hb hc hd hy
  unfold TenSeventhProfile at profile
  rcases profile with h13 | h14 | h18
  · rcases h13 with ⟨_,_,_,lower⟩
    omega
  · rcases h14 with ⟨_,_,_,bounds,_,_⟩
    have lower := bounds.1
    omega
  · rcases h18 with ⟨hq,he,ht,_⟩
    exact ⟨hq,he,ht⟩

end NeutralNineCap.EightBulkUpperTailSeventhRefinement

#print axioms NeutralNineCap.EightBulkUpperTailSeventhRefinement.returning_phase_nine_ten_seventh_profile
#print axioms NeutralNineCap.EightBulkUpperTailSeventhRefinement.returning_phase_nine_ten_seventh_nine
#print axioms NeutralNineCap.EightBulkUpperTailSeventhRefinement.returning_phase_nine_ten_seventh_ge_ten
#print axioms NeutralNineCap.EightBulkUpperTailSeventhRefinement.returning_phase_nine_ten_seventh_le_three

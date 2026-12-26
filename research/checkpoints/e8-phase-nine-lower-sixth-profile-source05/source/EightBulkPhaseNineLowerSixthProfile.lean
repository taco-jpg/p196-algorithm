import P196.NeutralNineCap.EightBulkPhaseElevenFiveHeadProfile

/-! A new lower-inlet restriction on the SAME positive 304*k return.
The phase-nine suffix [6,10,10,6] is an explicit hypothesis.
The new phase-eleven paired-head supplier constrains the actual fourth-last
carry at phase eleven in ten lower-inlet branches: three l=1 branches,
six l=0 branches, and one l=s branch. The actual phase-nine and phase-ten
edges then constrain the sixth-last cell and its entering carry, together
with the actual later inlet bits. The source03 successor also excludes the
middle (y,c)=(4,1) branch through its SAME actual phase-eleven five-cell tail.
The source04 successor adds the two (6,0) and (1,1) lower branches through
the actual seven-head fifth-cell profile, reusing that same physical adapter.
The source05 successor attaches the remaining (9,0) lower branch through
its actual thirteen-head tail; the earlier three public types stay exact.

This module neither supplies the suffix occurrence nor chooses an inlet,
a clock observation, an independent row, or a realization of an alternative.
SOURCE ONLY: FiveHeadProfile, Carry05, PhaseEleven02, and this consumer
are uncompiled; no compatible native input is asserted.
-/
namespace NeutralNineCap.EightBulkPhaseNineLowerSixthProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseElevenFiveHeadProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Actual inlet of the sixth-last phase-nine cap cell; width is at least six. -/
def sixthLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (2+(R 0).length)

/-- Actual inlet of the sixth-last phase-ten cap cell. -/
def sixthLastLowAtTen (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (2+(R 0).length)

/-- Actual inlet of the fifth-last phase-eleven cap cell. -/
def fifthLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (3+(R 0).length)

/-- Necessary lower-inlet alternatives. No converse realization is claimed.
y,c are the fifth-last phase-nine cell and inlet; q,e are the sixth-last
cell and inlet. f,t are the actual later inlets defined above. -/
def LowerOneSixthProfile (y c q e f t : Nat) : Prop :=
  (y=0 → c=0 →
    (q=4 ∧ e=1 ∧ (f=1 ∨ t=1)) ∨ (q=9 ∧ e=0 ∧ t=1)) ∧
  (y=3 → c=0 →
    1≤q ∧ q≤9 ∧ q≠5 ∧
    (q=1 → e=1 ∧ t=1) ∧
    (q=6 → e=0 → t=1) ∧ (q=9 → e=0)) ∧
  (y=7 → c=1 →
    11≤q ∧ q≤18 ∧ q≠15 ∧
    (q=11 → e=1 ∧ t=1) ∧
    (q=14 → e=0) ∧ (q=16 → e=0 → t=1))

/-- Necessary alternatives when the actual fourth-last phase-eleven inlet is zero.
The actual later sixth-last inlet f is unrestricted in these six branches. -/
def LowerZeroSixthProfile (y c q e t : Nat) : Prop :=
  (y=1 → c=0 →
    q≤8 ∧ q≠4 ∧ (q=3 → e=1 → t=0) ∧
    (q=8 → e=0 ∧ t=0)) ∧
  (y=5 → c=0 →
    q≤8 ∧ (q=4 → e=0 → t=0) ∧ (q=8 → e=1 → t=0)) ∧
  (y=8 → c=0 →
    (q=0 ∨ q=1 ∨ q=4 ∨ q=5) ∧
    (q=1 → e=0 ∧ t=0) ∧ (q=4 → e=1) ∧
    (q=5 → e=1 → t=0)) ∧
  (y=0 → c=1 →
    10≤q ∧ q≤18 ∧ (q=14 → e=0 ∧ t=0) ∧
    (q=18 → e=1 → t=0)) ∧
  (y=3 → c=1 →
    (q=10 ∨ q=11 ∨ q=15) ∧
    (q=11 → e=0 ∧ t=0) ∧ (q=15 → e=1 → t=0)) ∧
  (y=5 → c=1 →
    9≤q ∧ q≤18 ∧ (q=9 → e=1) ∧
    (q=13 → e=1 → t=0) ∧ (q=14 → e=1) ∧
    (q=18 → e=0 ∧ t=0))

/-- The remaining constrained lower branch uses the actual equality l=s. -/
def LowerMatchingSixthProfile (y c q e f t : Nat) : Prop :=
  y=4 → c=1 → (q=9 ∨ q=14) ∧ e=1 ∧ f=0 ∧ t=0

/-- All ten constrained lower-inlet branches in one SAME-history profile.
The first component retains source01's three actual l=1 branches exactly.
The last two components add six actual l=0 branches and the actual l=s branch.
No surviving alternative is asserted to occur. -/
def LowerSixthProfile (y c q e f t : Nat) : Prop :=
  LowerOneSixthProfile y c q e f t ∧
  LowerZeroSixthProfile y c q e t ∧
  LowerMatchingSixthProfile y c q e f t

/-- Two further lower branches use the SAME phase-eleven seven-head profile.
The final argument l is the actual fourth-last inlet at phase eleven. -/
def SevenHeadLowerSixthProfile (y c q e t l : Nat) : Prop :=
  (y=6 → c=0 →
    (q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=7 ∨ q=8) ∧
    (q=0 → e=0) ∧
    (q=1 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=4 → e=1 ∧ l=0) ∧
    (q=8 → e=0 ∧ t=0 ∧ l=1)) ∧
  (y=1 → c=1 →
    (q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=16 ∨ q=17 ∨ q=18) ∧
    (q=10 → e=0 ∧ l=0) ∧
    (q=11 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=18 → e=0 ∧ t=0 ∧ l=1))

/-- Necessary restrictions for the remaining (9,0) lower branch.
Every argument is supplied by the SAME actual phase-nine/ten/eleven rows.
The q=0,e=0 alternative keeps both t=l=0 and t=l=1; no realization is claimed. -/
def ThirteenHeadLowerSixthProfile (y c q e f t l : Nat) : Prop :=
  y=9 → c=0 →
    (q=0 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=7) ∧
    (q=0 → e=0 → l=t) ∧
    (q=0 → e=1 → l=1) ∧
    (q=2 → e=1 ∧ t=1 ∧ l=1) ∧
    (q=3 → e=0 ∧ t=0 ∧ l=1) ∧
    (q=4 → e=1 ∧ (l=1 ↔ f=1 ∧ t=1)) ∧
    (q=5 → e=0 ∧ l=1) ∧
    (q=7 → ((e=0 ∧ t=1) ∨ (e=1 ∧ t=0)) ∧ l=1)

private theorem zero_lower_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=s+v%10)
    (hlate : (Y+t)/10=1) :
    (q=4 ∧ e=1 ∧ (f=1 ∨ t=1)) ∨ (q=9 ∧ e=0 ∧ t=1) := by
  have linear : v=2*q+e := by omega
  have values : v=9 ∨ v=18 := by
    by_cases small : v<10
    · left
      by_cases below : v≤8
      · have inlet0 : s=0 := by omega
        omega
      · omega
    · right
      have inlet1 : s=1 := by omega
      omega
  rcases values with h9 | h18
  · left
    have fixed : q=4 ∧ e=1 := by omega
    have later : f=1 ∨ t=1 := by omega
    exact ⟨fixed.1,fixed.2,later⟩
  · right
    have fixed : q=9 ∧ e=0 ∧ t=1 := by omega
    exact fixed

private theorem three_lower_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=6+s+v%10)
    (hlate : (Y+t)/10=1) :
    1≤q ∧ q≤9 ∧ q≠5 ∧
    (q=1 → e=1 ∧ t=1) ∧
    (q=6 → e=0 → t=1) ∧ (q=9 → e=0) := by
  have linear : v=2*q+e := by omega
  have ranges : (3≤v ∧ v≤9) ∨ (12≤v ∧ v≤18) := by
    by_cases small : v<10
    · left
      by_cases lower : 3≤v
      · omega
      · have inlet0 : s=0 := by omega
        omega
    · right
      have inlet1 : s=1 := by omega
      omega
  have hq1 : 1≤q := by omega
  have hq9 : q≤9 := by omega
  have hq5 : q≠5 := by omega
  refine ⟨hq1,hq9,hq5,?_,?_,?_⟩
  · intro h1
    have fixed : e=1 ∧ v=3 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h6 he0
    have fixed : v=12 ∧ s=1 ∧ Y=9 := by omega
    omega
  · intro h9
    omega

private theorem seven_lower_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=5+s+(v+1)%10)
    (hlate : (Y+t)/10=1) :
    11≤q ∧ q≤18 ∧ q≠15 ∧
    (q=11 → e=1 ∧ t=1) ∧
    (q=14 → e=0) ∧ (q=16 → e=0 → t=1) := by
  have lower : 10≤q := by
    by_cases small : q<10
    · have fixed : q=9 ∧ e=1 ∧ v=9 := by omega
      omega
    · omega
  have linear : v+20=2*q+e := by omega
  have upper : v≤17 := by omega
  have ranges : (3≤v ∧ v≤8) ∨ (12≤v ∧ v≤17) := by
    by_cases small : v<10
    · left
      have not9 : v≠9 := by omega
      have inlet0 : s=0 := by omega
      omega
    · right
      have inlet1 : s=1 := by omega
      omega
  have hq11 : 11≤q := by omega
  have hq15 : q≠15 := by omega
  refine ⟨hq11,hq,hq15,?_,?_,?_⟩
  · intro h11
    have fixed : e=1 ∧ v=3 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h14
    omega
  · intro h16 he0
    have fixed : v=12 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem lower_profile_of_actual_edges
    (q y e c v p f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : c=(q+e)/10)
    (himage : v=(q+e)%10+(q+y/10)%10)
    (hp : p=(y+c)%10+y%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(p+s)%10+(v+(p+1)/10)%10)
    (hlate : l=(Y+t)/10)
    (supplied :
      ((c=0 ∧ (y=0 ∨ y=3)) ∨ (c=1 ∧ y=7)) → l=1) :
    LowerOneSixthProfile y c q e f t := by
  have image (hy : y≤9) : v=(q+e)%10+q%10 := by
    have quotient : y/10=0 := by omega
    simpa only [quotient,Nat.add_zero] using himage
  unfold LowerOneSixthProfile
  refine ⟨?_,?_,?_⟩
  · intro hy hc
    have inlet1 : l=1 := supplied (Or.inl ⟨hc,Or.inl hy⟩)
    have hp0 : p=0 := by omega
    have next : Y=s+v%10 := by omega
    exact zero_lower_sixth_fiber q e v f s Y t hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next (by omega)
  · intro hy hc
    have inlet1 : l=1 := supplied (Or.inl ⟨hc,Or.inr hy⟩)
    have hp6 : p=6 := by omega
    have next : Y=6+s+v%10 := by omega
    exact three_lower_sixth_fiber q e v f s Y t hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next (by omega)
  · intro hy hc
    have inlet1 : l=1 := supplied (Or.inr ⟨hc,hy⟩)
    have hp15 : p=15 := by omega
    have next : Y=5+s+(v+1)%10 := by omega
    exact seven_lower_sixth_fiber q e v f s Y t hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next (by omega)


private theorem one_zero_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=2+s+v%10)
    (hlate : (Y+t)/10=0) :
    q≤8 ∧ q≠4 ∧ (q=3 → e=1 → t=0) ∧
    (q=8 → e=0 ∧ t=0) := by
  have linear : v=2*q+e := by omega
  have ranges : v≤7 ∨ (10≤v ∧ v≤16) := by
    by_cases small : v<10
    · left
      have not9 : v≠9 := by omega
      have inlet0 : s=0 := by omega
      omega
    · right
      have inlet1 : s=1 := by omega
      omega
  have upper : q≤8 := by omega
  have not4 : q≠4 := by omega
  refine ⟨upper,not4,?_,?_⟩
  · intro h3 he1
    have fixed : v=7 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h8
    have fixed : e=0 ∧ v=16 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem five_zero_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=s+(v+1)%10)
    (hlate : (Y+t)/10=0) :
    q≤8 ∧ (q=4 → e=0 → t=0) ∧ (q=8 → e=1 → t=0) := by
  have linear : v=2*q+e := by omega
  have upper : v≤17 := by
    by_cases small : v<10
    · omega
    · have inlet1 : s=1 := by omega
      omega
  have hq8 : q≤8 := by omega
  refine ⟨hq8,?_,?_⟩
  · intro h4 he0
    have fixed : v=8 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h8 he1
    have fixed : v=17 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem eight_zero_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=6+s+(v+1)%10)
    (hlate : (Y+t)/10=0) :
    (q=0 ∨ q=1 ∨ q=4 ∨ q=5) ∧
    (q=1 → e=0 ∧ t=0) ∧ (q=4 → e=1) ∧
    (q=5 → e=1 → t=0) := by
  have linear : v=2*q+e := by omega
  have ranges : v≤2 ∨ v=9 ∨ (10≤v ∧ v≤11) := by
    by_cases small : v<9
    · left
      have inlet0 : s=0 := by omega
      omega
    · by_cases boundary : v=9
      · exact Or.inr (Or.inl boundary)
      · right
        right
        have inlet1 : s=1 := by omega
        omega
  have values : q=0 ∨ q=1 ∨ q=4 ∨ q=5 := by omega
  refine ⟨values,?_,?_,?_⟩
  · intro h1
    have fixed : e=0 ∧ v=2 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h4
    omega
  · intro h5 he1
    have fixed : v=11 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem zero_one_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=1+s+v%10)
    (hlate : (Y+t)/10=0) :
    10≤q ∧ q≤18 ∧ (q=14 → e=0 ∧ t=0) ∧
    (q=18 → e=1 → t=0) := by
  have lower : 10≤q := by
    by_cases small : q<10
    · have fixed : q=9 ∧ e=1 ∧ v=9 := by omega
      omega
    · omega
  have linear : v+20=2*q+e := by omega
  refine ⟨lower,hq,?_,?_⟩
  · intro h14
    have fixed : e=0 ∧ v=8 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h18 he1
    have fixed : v=17 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem three_one_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=7+s+v%10)
    (hlate : (Y+t)/10=0) :
    (q=10 ∨ q=11 ∨ q=15) ∧
    (q=11 → e=0 ∧ t=0) ∧ (q=15 → e=1 → t=0) := by
  have lower : 10≤q := by
    by_cases small : q<10
    · have fixed : q=9 ∧ e=1 ∧ v=9 := by omega
      omega
    · omega
  have linear : v+20=2*q+e := by omega
  have ranges : v≤2 ∨ (10≤v ∧ v≤11) := by
    by_cases small : v<10
    · left
      have not9 : v≠9 := by omega
      have inlet0 : s=0 := by omega
      omega
    · right
      have inlet1 : s=1 := by omega
      omega
  have values : q=10 ∨ q=11 ∨ q=15 := by omega
  refine ⟨values,?_,?_⟩
  · intro h11
    have fixed : e=0 ∧ v=2 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h15 he1
    have fixed : v=11 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem five_one_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=1+s+(v+1)%10)
    (hlate : (Y+t)/10=0) :
    9≤q ∧ q≤18 ∧ (q=9 → e=1) ∧
    (q=13 → e=1 → t=0) ∧ (q=14 → e=1) ∧
    (q=18 → e=0 ∧ t=0) := by
  have lower : 9≤q := by omega
  refine ⟨lower,hq,?_,?_,?_,?_⟩
  · intro h9
    omega
  · intro h13 he1
    have fixed : v=7 ∧ s=0 ∧ Y=9 := by omega
    omega
  · intro h14
    by_cases he0 : e=0
    · have fixed : v=8 ∧ s=0 ∧ Y=10 := by omega
      omega
    · omega
  · intro h18
    have fixed : e=0 ∧ v=16 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem matching_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(9+s)%10+(v+1)%10)
    (hlate : (Y+t)/10=s) :
    (q=9 ∨ q=14) ∧ e=1 ∧ f=0 ∧ t=0 := by
  have upper : v≤17 := by
    by_cases small : q<10
    · have fixed : q=9 ∧ e=1 ∧ v=9 := by omega
      omega
    · have linear : v+20=2*q+e := by omega
      omega
  have value : v=9 := by
    by_cases small : v<9
    · have inlet0 : s=0 := by omega
      omega
    · by_cases boundary : v=9
      · exact boundary
      · have inlet1 : s=1 := by omega
        omega
  have bits : s=0 ∧ f=0 ∧ t=0 := by omega
  have inputs : (q=9 ∨ q=14) ∧ e=1 := by
    by_cases small : q<10
    · omega
    · have linear : v+20=2*q+e := by omega
      omega
  exact ⟨inputs.1,inputs.2,bits.2.1,bits.2.2⟩

private theorem complete_lower_profile_of_actual_edges
    (q y e c v p f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : c=(q+e)/10)
    (himage : v=(q+e)%10+(q+y/10)%10)
    (hp : p=(y+c)%10+y%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(p+s)%10+(v+(p+1)/10)%10)
    (hlate : l=(Y+t)/10)
    (supplied : LowerInletProfile y c s l) :
    LowerSixthProfile y c q e f t := by
  have image (hy : y≤9) : v=(q+e)%10+q%10 := by
    have quotient : y/10=0 := by omega
    simpa only [quotient,Nat.add_zero] using himage
  unfold LowerSixthProfile
  refine ⟨lower_profile_of_actual_edges q y e c v p f s Y t l
    hq he hv hf hs ht hcarry himage hp hnext hY hlate supplied.1,?_,?_⟩
  · unfold LowerZeroSixthProfile
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inl ⟨hc,Or.inl hy⟩)
      have hp2 : p=2 := by omega
      have next : Y=2+s+v%10 := by omega
      exact one_zero_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inl ⟨hc,Or.inr (Or.inl hy)⟩)
      have hp10 : p=10 := by omega
      have next : Y=s+(v+1)%10 := by omega
      exact five_zero_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inl ⟨hc,Or.inr (Or.inr hy)⟩)
      have hp16 : p=16 := by omega
      have next : Y=6+s+(v+1)%10 := by omega
      exact eight_zero_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inr ⟨hc,Or.inl hy⟩)
      have hp1 : p=1 := by omega
      have next : Y=1+s+v%10 := by omega
      exact zero_one_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inr ⟨hc,Or.inr (Or.inl hy)⟩)
      have hp7 : p=7 := by omega
      have next : Y=7+s+v%10 := by omega
      exact three_one_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
    · intro hy hc
      have inlet0 : l=0 := supplied.2.1 (Or.inr ⟨hc,Or.inr (Or.inr hy)⟩)
      have hp11 : p=11 := by omega
      have next : Y=1+s+(v+1)%10 := by omega
      exact five_one_sixth_fiber q e v f s Y t hq he hv hf hs ht
        (by omega) (image (by omega)) hnext next (by omega)
  · unfold LowerMatchingSixthProfile
    intro hy hc
    have matched : l=s := supplied.2.2 hy hc
    have hp9 : p=9 := by omega
    have next : Y=(9+s)%10+(v+1)%10 := by omega
    exact matching_sixth_fiber q e v f s Y t hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next (by omega)

/-- Conditional scalar transfer of the independently audited seven-head fiber. -/
private theorem six_zero_seven_head_fiber
    (q e v f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=2+s+(v+1)%10)
    (hlate : l=(Y+t)/10)
    (profile : SevenHeadFifthProfile Y t l) :
    (q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=7 ∨ q=8) ∧
    (q=0 → e=0) ∧
    (q=1 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=4 → e=1 ∧ l=0) ∧
    (q=8 → e=0 ∧ t=0 ∧ l=1) := by
  unfold SevenHeadFifthProfile at profile
  have qfiber : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=7 ∨ q=8 := by
    omega
  refine ⟨qfiber, ?_, ?_, ?_, ?_⟩
  · intro h0
    omega
  · intro h1
    omega
  · intro h4
    omega
  · intro h8
    omega

private theorem one_one_seven_head_fiber
    (q e v f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=3+s+v%10)
    (hlate : l=(Y+t)/10)
    (profile : SevenHeadFifthProfile Y t l) :
    (q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=16 ∨ q=17 ∨ q=18) ∧
    (q=10 → e=0 ∧ l=0) ∧
    (q=11 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=18 → e=0 ∧ t=0 ∧ l=1) := by
  unfold SevenHeadFifthProfile at profile
  have qfiber : q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=16 ∨ q=17 ∨ q=18 := by
    omega
  refine ⟨qfiber, ?_, ?_, ?_⟩
  · intro h10
    omega
  · intro h11
    omega
  · intro h18
    omega

private theorem seven_head_of_actual_rows
    (y c m p s a : Nat)
    (hs : s≤1)
    (hm : m=(y+c)/10)
    (hp : p=(y+c)%10+y%10)
    (ha : a=3+m+(p+s)/10+(p+1)%10)
    (branch : (y=6 ∧ c=0) ∨ (y=1 ∧ c=1)) :
    m=0 ∧ a=7 := by
  rcases branch with ⟨hy,hc⟩ | ⟨hy,hc⟩ <;> omega

private theorem seven_head_lower_profile_of_actual_edges
    (q y e c v p f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : c=(q+e)/10)
    (himage : v=(q+e)%10+(q+y/10)%10)
    (hp : p=(y+c)%10+y%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(p+s)%10+(v+(p+1)/10)%10)
    (hlate : l=(Y+t)/10)
    (supplied : (y=6 ∧ c=0) ∨ (y=1 ∧ c=1) →
      SevenHeadFifthProfile Y t l) :
    SevenHeadLowerSixthProfile y c q e t l := by
  have image (hy : y≤9) : v=(q+e)%10+q%10 := by
    have quotient : y/10=0 := by omega
    simpa only [quotient,Nat.add_zero] using himage
  unfold SevenHeadLowerSixthProfile
  constructor
  · intro hy hc
    have hp12 : p=12 := by omega
    have next : Y=2+s+(v+1)%10 := by omega
    exact six_zero_seven_head_fiber q e v f s Y t l hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next hlate
      (supplied (Or.inl ⟨hy,hc⟩))
  · intro hy hc
    have hp3 : p=3 := by omega
    have next : Y=3+s+v%10 := by omega
    exact one_one_seven_head_fiber q e v f s Y t l hq he hv hf hs ht
      (by omega) (image (by omega)) hnext next hlate
      (supplied (Or.inr ⟨hy,hc⟩))

/-- Conditional scalar attachment of the actual thirteen-head profile.
The three v ranges preserve the genuine s=(v+f)/10 correlation. -/
private theorem nine_zero_thirteen_head_fiber
    (q e v f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=8+s+(v+1)%10)
    (hlate : l=(Y+t)/10)
    (profile : ThirteenHeadFifthProfile Y t l) :
    (q=0 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=7) ∧
    (q=0 → e=0 → l=t) ∧
    (q=0 → e=1 → l=1) ∧
    (q=2 → e=1 ∧ t=1 ∧ l=1) ∧
    (q=3 → e=0 ∧ t=0 ∧ l=1) ∧
    (q=4 → e=1 ∧ (l=1 ↔ f=1 ∧ t=1)) ∧
    (q=5 → e=0 ∧ l=1) ∧
    (q=7 → ((e=0 ∧ t=1) ∨ (e=1 ∧ t=0)) ∧ l=1) := by
  have output :
      (Y=1 ∨ Y=3 ∨ Y=4 ∨ Y=5 ∨ Y=6 ∨ Y=8 ∨ Y=9 ∨
        Y=10 ∨ Y=14 ∨ Y=15) ∧
      (Y=10 → l=1) ∧
      (Y=14 → t=1 ∧ l=1) ∧
      (Y=15 → t=0 ∧ l=1) := by
    clear hq he hv hf hs hcarry himage hnext hY hlate q e v f s
    unfold ThirteenHeadFifthProfile at profile
    refine ⟨?_,?_,?_,?_⟩
    · omega
    · intro h10
      omega
    · intro h14
      omega
    · intro h15
      omega
  clear profile
  have qsmall : q<10 := by omega
  have esmall : q+e<10 := by omega
  have linear : v=2*q+e := by omega
  have casesY :
      (v≤8 ∧ Y=v+9) ∨ (v=9 ∧ Y=8+f) ∨ (10≤v ∧ Y=v) := by
    by_cases hsmall : v≤8
    · exact Or.inl ⟨hsmall,by omega⟩
    · by_cases hnine : v=9
      · exact Or.inr (Or.inl ⟨hnine,by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  have Ylow : 8≤Y := by omega
  have values : Y=8 ∨ Y=9 ∨ Y=10 ∨ Y=14 ∨ Y=15 := by
    have out := output.1
    omega
  have qfiber : q=0 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=7 := by
    omega
  refine ⟨qfiber,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h0 he0
    have Y9 : Y=9 := by omega
    omega
  · intro h0 he1
    have Y10 : Y=10 := by omega
    exact output.2.1 Y10
  · intro h2
    have he1 : e=1 := by omega
    have Y14 : Y=14 := by omega
    exact ⟨he1,(output.2.2.1 Y14).1,(output.2.2.1 Y14).2⟩
  · intro h3
    have he0 : e=0 := by omega
    have Y15 : Y=15 := by omega
    exact ⟨he0,(output.2.2.2 Y15).1,(output.2.2.2 Y15).2⟩
  · intro h4
    have he1 : e=1 := by omega
    have Ymiddle : Y=8+f := by omega
    refine ⟨he1,?_⟩
    constructor
    · intro hl1
      omega
    · intro hboth
      rcases hboth with ⟨hf1,ht1⟩
      omega
  · intro h5
    have he0 : e=0 := by omega
    have Y10 : Y=10 := by omega
    exact ⟨he0,output.2.1 Y10⟩
  · intro h7
    by_cases he0 : e=0
    · have Y14 : Y=14 := by omega
      exact ⟨Or.inl ⟨he0,(output.2.2.1 Y14).1⟩,(output.2.2.1 Y14).2⟩
    · have he1 : e=1 := by omega
      have Y15 : Y=15 := by omega
      exact ⟨Or.inr ⟨he1,(output.2.2.2 Y15).1⟩,(output.2.2.2 Y15).2⟩

private theorem thirteen_head_lower_profile_of_actual_edges
    (q y e c v p f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : c=(q+e)/10)
    (himage : v=(q+e)%10+(q+y/10)%10)
    (hp : p=(y+c)%10+y%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(p+s)%10+(v+(p+1)/10)%10)
    (hlate : l=(Y+t)/10)
    (supplied : y=9 → c=0 → ThirteenHeadFifthProfile Y t l) :
    ThirteenHeadLowerSixthProfile y c q e f t l := by
  unfold ThirteenHeadLowerSixthProfile
  intro hy9 hc0
  have p18 : p=18 := by simpa only [hy9,hc0] using hp
  have quotient : y/10=0 := by omega
  have image : v=(q+e)%10+q%10 := by
    simpa only [quotient,Nat.add_zero] using himage
  have next : Y=8+s+(v+1)%10 := by omega
  exact nine_zero_thirteen_head_fiber q e v f s Y t l hq he hv hf hs ht
    (by omega) image hnext next hlate (supplied hy9 hc0)

private theorem thirteen_head_of_actual_rows
    (y c m p s a : Nat)
    (hs : s≤1)
    (hm : m=(y+c)/10)
    (hp : p=(y+c)%10+y%10)
    (ha : a=3+m+(p+s)/10+(p+1)%10)
    (hy9 : y=9) (hc0 : c=0) :
    m=0 ∧ a=13 := by
  have m0 : m=0 := by omega
  have p18 : p=18 := by omega
  have a13 : a=13 := by omega
  exact ⟨m0,a13⟩

/-- The matched actual inlet fixes the SAME fifth-last phase-eleven cell. -/
private theorem matching_actual_fifth_value
    (q e v f s p Y : Nat)
    (hq : q=9 ∨ q=14) (he : e=1) (hf : f=0)
    (hv : v=(q+e)%10+q%10) (hp : p=9)
    (hs : s=(v+f)/10)
    (hY : Y=(p+s)%10+(v+(p+1)/10)%10) :
    s=0 ∧ Y=9 := by
  have v9 : v=9 := by rcases hq with h9 | h14 <;> omega
  have s0 : s=0 := by omega
  exact ⟨s0,by omega⟩

/-- All ten constrained lower-inlet sixth-cell branches of the SAME complete
return. All six displayed values are actual cells or carries. The three
source01 branches are retained; the additional branches use the actual
l=0 or l=s supplier. The suffix occurrence and width margin remain explicit.
No chosen inlet, clock alignment, or realization is asserted. -/
private theorem returning_phase_nine_lower_profile_and_exclusion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    LowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) ∧
      (capCell k R 9 5=4 → fifthLastLowAtNine k R=1 → False) ∧
    SevenHeadLowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (fifthLastLowAtEleven k R) (fourthLastLowAtEleven k R) ∧
    ThirteenHeadLowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R)
      (fourthLastLowAtEleven k R) := by
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb0,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤5) : A u i=capCell k R u (6-i) := by
    have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(6-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(6-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(6-i))
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 6=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+6)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 6=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 6=1 := by rw [hhighEnd] <;> rfl
  have hodd9 (i : Nat) (hi : i≤5) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hparity : ¬9%2=0 := by omega
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen] <;> omega)
      (by rw [hcrop] <;> omega)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> omega)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_false,Nat.add_assoc]
      using hh
  have heven10 (i : Nat) (hi : 1≤i) (hi5 : i≤5) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hparity : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen] <;> omega)
      (by rw [hcrop] <;> omega)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> omega)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_true,hj] using hh
  have cap92 : A 9 2=capCell k R 9 4 := hcap 9 2 (by omega)
  have cap93 : A 9 3=capCell k R 9 3 := hcap 9 3 (by omega)
  have cap94 : A 9 4=capCell k R 9 2 := hcap 9 4 (by omega)
  have cap95 : A 9 5=capCell k R 9 1 := hcap 9 5 (by omega)
  have start : A 9 2=6 ∧ A 9 3=10 ∧ A 9 4=10 ∧ A 9 5=6 := by
    omega
  have l92 : L 9 2≤1 := hL 9 2
  have l93 : L 9 3≤1 := hL 9 3
  have l94 : L 9 4≤1 := hL 9 4
  have l95 : L 9 5≤1 := hL 9 5
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have lo93 : L 9 4=(A 9 3+L 9 3)/10 := hlow 9 3 (by omega)
  have lo94 : L 9 5=(A 9 4+L 9 4)/10 := hlow 9 4 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have hi94 : H 9 4=(A 9 4+H 9 5)/10 := hhigh 9 4 (by omega)
  have hi95 : H 9 5=(A 9 5+H 9 6)/10 := hhigh 9 5 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    hodd9 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
    hodd9 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
    hodd9 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 :=
    hodd9 3 (by omega)
  have od94 : A 10 4=(A 9 4+L 9 4)%10+(A 9 4+H 9 5)%10 :=
    hodd9 4 (by omega)
  have od95 : A 10 5=(A 9 5+L 9 5)%10+(A 9 5+H 9 6)%10 :=
    hodd9 5 (by omega)
  have reverse9 : H 9 2=0 ∧ H 9 3=1 := by omega
  have reverse91 : H 9 1=A 9 1/10 := by
    simpa only [reverse9.1,Nat.add_zero] using hi91
  have row10 : A 10 2=13+L 9 2 ∧ A 10 3=1 ∧ A 10 4=1 ∧ A 10 5=13 := by
    omega
  have l102 : L 10 2≤1 := hL 10 2
  have l103 : L 10 3≤1 := hL 10 3
  have l104 : L 10 4≤1 := hL 10 4
  have l105 : L 10 5≤1 := hL 10 5
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have lo103 : L 10 4=(A 10 3+L 10 3)/10 := hlow 10 3 (by omega)
  have lo104 : L 10 5=(A 10 4+L 10 4)/10 := hlow 10 4 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have hi104 : H 10 4=(A 10 4+H 10 5)/10 := hhigh 10 4 (by omega)
  have hi105 : H 10 5=(A 10 5+H 10 6)/10 := hhigh 10 5 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
    heven10 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 :=
    heven10 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 :=
    heven10 3 (by omega) (by omega)
  have ev104 : A 11 4=(A 10 4+L 10 4)%10+(A 10 3+H 10 4)%10 :=
    heven10 4 (by omega) (by omega)
  have ev105 : A 11 5=(A 10 5+L 10 5)%10+(A 10 4+H 10 5)%10 :=
    heven10 5 (by omega) (by omega)
  have reverse10 : H 10 2=1 := by omega
  have reverse101 : H 10 1=(A 10 1+1)/10 := by
    simpa only [reverse10] using hi101
  have rowa : A 11 2=3+L 9 2+(A 10 1+L 10 1)/10+(A 10 1+1)%10 := by
    omega
  have row11 : A 11 3=5+L 9 2 ∧ A 11 4=2 ∧ A 11 5=5 := by
    omega
  have oddq : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+A 9 1/10)%10 := by
    simpa only [reverse91] using od90
  have oddy : A 10 1=(A 9 1+L 9 1)%10+A 9 1%10 := by
    simpa only [reverse9.1,Nat.add_zero] using od91
  have evenp : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+(A 10 1+1)/10)%10 := by
    simpa only [reverse101] using ev101
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have cy : A 9 1=capCell k R 9 5 := hcap 9 1 (by omega)
  have cq : A 9 0=capCell k R 9 6 := hcap 9 0 (by omega)
  have cc : L 9 1=fifthLastLowAtNine k R := by
    have hj : j+1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j+1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have ce : L 9 0=sixthLastLowAtNine k R := rfl
  have cf : L 10 0=sixthLastLowAtTen k R := rfl
  have ct : L 11 1=fifthLastLowAtEleven k R := by
    have hj : j+1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+1)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (3+(R 0).length)
    rw [hj]
  have cap112 : A 11 2=capCell k R 11 4 := hcap 11 2 (by omega)
  have cap113 : A 11 3=capCell k R 11 3 := hcap 11 3 (by omega)
  have cap114 : A 11 4=capCell k R 11 2 := hcap 11 4 (by omega)
  have cap115 : A 11 5=capCell k R 11 1 := hcap 11 5 (by omega)
  have low112 : L 11 2=fourthLastLowAtEleven k R := by
    have hj : j+2=4+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+2)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (4+(R 0).length)
    rw [hj]
  have low101 : L 10 1=fifthLastLowAtTen k R := by
    have hj : j+1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 10) (rightFrameAt 10).lowIn (j+1)=
      lowAt (Q 10) (rightFrameAt 10).lowIn (3+(R 0).length)
    rw [hj]
  have correlation : LowerInletProfile (A 9 1) (L 9 1) (L 10 1) (L 11 2) := by
    have supplied := returning_phase_nine_lower_inlet_correlation
      k R hk h (by omega) ha hb hc hd
    simpa only [←cy,←cc,←low101,←low112] using supplied
  have result := complete_lower_profile_of_actual_edges
    (A 9 0) (A 9 1) (L 9 0) (L 9 1)
    (A 10 0) (A 10 1) (L 10 0) (L 10 1)
    (A 11 1) (L 11 1) (L 11 2)
    (hA 9 0) (hL 9 0) (hA 10 0) (hL 10 0) (hL 10 1) (hL 11 1)
    lo90 oddq oddy lo100 evenp lo111 correlation
  have cap111Seven : A 11 1=capCell k R 11 5 := hcap 11 1 (by omega)
  have sevenSupply (branch : (A 9 1=6 ∧ L 9 1=0) ∨ (A 9 1=1 ∧ L 9 1=1)) :
      SevenHeadFifthProfile (A 11 1) (L 11 1) (L 11 2) := by
    have fixed := seven_head_of_actual_rows (A 9 1) (L 9 1) (L 9 2)
      (A 10 1) (L 10 1) (A 11 2) (hL 10 1) lo91 oddy rowa branch
    have third5 : A 11 3=5 := by
      simpa only [fixed.1,Nat.add_zero] using row11.1
    have supplied := returning_phase_eleven_seven_head_fifth_profile
      k R hk h (by omega) (cap112.symm.trans fixed.2)
      (cap113.symm.trans third5) (cap114.symm.trans row11.2.1)
      (cap115.symm.trans row11.2.2)
    change SevenHeadFifthProfile (capCell k R 11 5)
      (fifthLastLowAtEleven k R) (fourthLastLowAtEleven k R) at supplied
    simpa only [←cap111Seven,←ct,←low112] using supplied
  have further := seven_head_lower_profile_of_actual_edges
    (A 9 0) (A 9 1) (L 9 0) (L 9 1)
    (A 10 0) (A 10 1) (L 10 0) (L 10 1)
    (A 11 1) (L 11 1) (L 11 2)
    (hA 9 0) (hL 9 0) (hA 10 0) (hL 10 0) (hL 10 1) (hL 11 1)
    lo90 oddq oddy lo100 evenp lo111 sevenSupply
  have thirteenSupply (hy9 : A 9 1=9) (hc0 : L 9 1=0) :
      ThirteenHeadFifthProfile (A 11 1) (L 11 1) (L 11 2) := by
    have fixed := thirteen_head_of_actual_rows
      (A 9 1) (L 9 1) (L 9 2) (A 10 1) (L 10 1) (A 11 2)
      (hL 10 1) lo91 oddy rowa hy9 hc0
    have third5 : A 11 3=5 := by
      simpa only [fixed.1,Nat.add_zero] using row11.1
    have supplied := returning_phase_eleven_thirteen_head_fifth_profile
      k R hk h (Nat.le_trans (by decide : 5≤6) hw)
      (cap112.symm.trans fixed.2) (cap113.symm.trans third5)
      (cap114.symm.trans row11.2.1) (cap115.symm.trans row11.2.2)
    change ThirteenHeadFifthProfile (capCell k R 11 5)
      (fifthLastLowAtEleven k R) (fourthLastLowAtEleven k R) at supplied
    simpa only [←cap111Seven,←ct,←low112] using supplied
  have lastLower := thirteen_head_lower_profile_of_actual_edges
    (A 9 0) (A 9 1) (L 9 0) (L 9 1)
    (A 10 0) (A 10 1) (L 10 0) (L 10 1)
    (A 11 1) (L 11 1) (L 11 2)
    (hA 9 0) (hL 9 0) (hA 10 0) (hL 10 0) (hL 10 1) (hL 11 1)
    lo90 oddq oddy lo100 evenp lo111 thirteenSupply
  refine ⟨by simpa only [cy,cc,cq,ce,cf,ct] using result,?_,
    by simpa only [cy,cc,cq,ce,ct,low112] using further,
    by simpa only [cy,cc,cq,ce,cf,ct,low112] using lastLower⟩
  intro hy4 hc1
  have y4 : A 9 1=4 := cy.trans hy4
  have c1 : L 9 1=1 := cc.trans hc1
  have matched : (A 9 0=9 ∨ A 9 0=14) ∧ L 9 0=1 ∧ L 10 0=0 ∧ L 11 1=0 :=
    result.2.2 y4 c1
  have p9 : A 10 1=9 := by
    simpa only [y4,c1] using oddy
  have yquot : A 9 1/10=0 := by omega
  have image : A 10 0=(A 9 0+L 9 0)%10+A 9 0%10 := by
    simpa only [yquot,Nat.add_zero] using oddq
  have next := matching_actual_fifth_value (A 9 0) (L 9 0)
    (A 10 0) (L 10 0) (L 10 1) (A 10 1) (A 11 1)
    matched.1 matched.2.1 matched.2.2.1 image p9 lo100 evenp
  have inlet92 : L 9 2=0 := by
    simpa only [y4,c1] using lo91
  have head3 : A 11 2=3 := by
    simpa only [inlet92,p9,next.1] using rowa
  have third5 : A 11 3=5 := by
    simpa only [inlet92,Nat.add_zero] using row11.1
  have cap111 : A 11 1=capCell k R 11 5 := hcap 11 1 (by omega)
  have actual_t0 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length)=0 := ct.symm.trans matched.2.2.2
  exact returning_phase_eleven_nine_three_tail_impossible
    k R hk h (by omega) (cap111.symm.trans next.2)
    (cap112.symm.trans head3) (cap113.symm.trans third5)
    (cap114.symm.trans row11.2.1) (cap115.symm.trans row11.2.2) actual_t0


/-- The original ten-branch profile, projected from the shared actual adapter. -/
theorem returning_phase_nine_lower_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    LowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) := by
  exact (returning_phase_nine_lower_profile_and_exclusion
    k R hk h hw ha hb hc hd).1

/-- The middle lower-inlet branch is impossible on the SAME complete return.
Its actual [9,3,5,2,5] phase-eleven tail forces contradictory phase-thirteen
carries through the original crop15 and terminal17/20 constraints. -/
theorem returning_phase_nine_middle_lower_inlet_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy4 : capCell k R 9 5=4)
    (hc1 : fifthLastLowAtNine k R=1) : False := by
  exact (returning_phase_nine_lower_profile_and_exclusion
    k R hk h hw ha hb hc hd).2.1 hy4 hc1

/-- Twelve necessary lower-inlet branches on one complete return.
The first ten remain unchanged. The two additional branches constrain q,e,t
and the actual phase-eleven fourth-last inlet through the SAME seven-head
tail. Neither additional whole branch is excluded or asserted realizable. -/
theorem returning_phase_nine_twelve_lower_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    LowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) ∧
    SevenHeadLowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (fifthLastLowAtEleven k R) (fourthLastLowAtEleven k R) := by
  have complete := returning_phase_nine_lower_profile_and_exclusion
    k R hk h hw ha hb hc hd
  exact ⟨complete.1,complete.2.2.1⟩

/-- Thirteen necessary lower-inlet profiles on the SAME positive return.
The additional (9,0) branch uses its actual phase-eleven [Y,13,5,2,5] tail.
All q,e,f,t,l values below are actual cells or forward inlets; no independent
witness, missing suffix occurrence, or branch realization is supplied. -/
theorem returning_phase_nine_thirteen_lower_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    LowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) ∧
    SevenHeadLowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (fifthLastLowAtEleven k R) (fourthLastLowAtEleven k R) ∧
    ThirteenHeadLowerSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R)
      (fourthLastLowAtEleven k R) := by
  have complete := returning_phase_nine_lower_profile_and_exclusion
    k R hk h hw ha hb hc hd
  exact ⟨complete.1,complete.2.2⟩

#print axioms returning_phase_nine_lower_sixth_profile
#print axioms returning_phase_nine_middle_lower_inlet_impossible
#print axioms returning_phase_nine_twelve_lower_sixth_profile
#print axioms returning_phase_nine_thirteen_lower_sixth_profile

end NeutralNineCap.EightBulkPhaseNineLowerSixthProfile

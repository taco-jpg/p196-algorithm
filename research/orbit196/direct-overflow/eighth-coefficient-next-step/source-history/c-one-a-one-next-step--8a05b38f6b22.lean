import Lean
import P196.Direct196Overflow.COneAOneEarlierCut

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME two-growth history narrows the next J/H/G triple to(1,11,2)
or(5,15,11). In the first branch the following R coefficient is3,4,or9.
Thus a following R coefficient1or2 requires the second branch.
All earlier witnesses and cuts are retained. The extra room premise is
explicit. This is neither an all-nine suffix nor a strict-return theorem.
The two private Nat lemmas were supplied by width_peer, cbf7522b60004251b7e71fbc670c25ad5b5dfd12.
-/
namespace Direct196Overflow.COneAOneNextStep
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneEarlierCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseNextStep[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

/-!
SOURCE_ONLY_UNCOMPILED_PRIVATE_SNIPPET.
Insert into the owning physical module after its existing Foundation import.
These lemmas retain the exact SAME-row scalar premises requested for the
next J/H/G/R cut. No finite enumeration or independent import graph.
-/

private theorem next_middle_nine_cases
    (a b h k y z : Nat)
    (boundA : a ≤ 18)
    (boundB : b ≤ 1) (boundH : h ≤ 1) (boundK : k ≤ 1)
    (jReverse : (a+b)/10=0)
    (emitY : y=(a+1)%10+9)
    (hReverse : (y+h)/10=1)
    (emitZ : z=y%10+(y+h)%10)
    (zCases : z=2 ∨ z=11)
    (rNine : 9=(z+1)%10+(16+k)%10) :
    (a=1 ∧ y=11 ∧ z=2 ∧ h=0 ∧ k=0) ∨
    (a=5 ∧ y=15 ∧ z=11 ∧ h=1 ∧ k=1) := by
  rcases zCases with two | eleven
  · left
    omega
  · right
    omega

private theorem preceding_one_output_at_least_three
    (y h z k l r : Nat)
    (yLower : 1 ≤ y)
    (hBound : h ≤ 1) (kBound : k ≤ 1) (lBound : l ≤ 1)
    (hReverse : (y+h)/10=0)
    (emitZ : z=(y+1)%10+(y+h)%10)
    (gReverse : k=(z+l)/10)
    (emitR : r=z%10+(2+k)%10) :
    3 ≤ r := by
  omega

theorem two_growth_next_step
    (L i : Nat) (j h g r p d : Nat → Nat)
    (positive : 0<i) (room : i+4<L)
    (adJ : Admissible L j)
    (adH : Admissible (L+1) h) (adG : Admissible (L+1) g)
    (adR : Admissible (L+2) r) (adP : Admissible (L+2) p)
    (growingJ : carry j L=1) (zeroH : carry h (L+1)=0)
    (growingG : carry g (L+1)=1)
    (zeroR : carry r (L+2)=0) (zeroP : carry p (L+2)=0)
    (mapJ : ∀ a,a<L+1 → nextColumns j L a=h a)
    (mapH : ∀ a,a<L+1 → nextColumns h (L+1) a=g a)
    (mapG : ∀ a,a<L+2 → nextColumns g (L+1) a=r a)
    (mapR : ∀ a,a<L+2 → nextColumns r (L+2) a=p a)
    (mapP : ∀ a,a<L+2 → nextColumns p (L+2) a=d a)
    (previousJ : j (i-1)=0)
    (lowH : carry h i=0) (farH : carry h (L+1-i)=0)
    (previousG : g (i-1)=11)
    (cut : OneZeroCut (L+2) i r p) (nine : r i=9) :
    ((r (i+1)=9 ∧ r (i+2)=9 ∧ r (i+3)=9 ∧
    p i=9 ∧ p (i+1)=9 ∧ p (i+2)=9 ∧ p (i+3)=9 ∧
    OneZeroCut (L+2) (i+4) r p ∧
    h i=3 ∧ h (i+1)=11 ∧ g i=7 ∧ g (i+1)=2 ∧
    7≤h (i+2) ∧ h (i+2)≤9 ∧
    carry h (i+2)=1 ∧ carry h (L+1-(i+2))=0 ∧
    (j i=3 ∨ j i=12) ∧ (j (i+1)=8 ∨ j (i+1)=17)) ∧
    j (i+1)=17 ∧ j (i+2)=9 ∧ h (i+2)=7 ∧ g (i+2)=16 ∧
    carry j (i+2)=1 ∧ carry j (L-(i+2))=0 ∧
    carry j (L-(i+3))=0 ∧ carry h (L+1-(i+3))=1) ∧
    ((j (i+3)=1 ∧ h (i+3)=11 ∧ g (i+3)=2 ∧
       carry h (L+1-(i+4))=0 ∧ carry g (L+1-(i+3))=0) ∨
     (j (i+3)=5 ∧ h (i+3)=15 ∧ g (i+3)=11 ∧
       carry h (L+1-(i+4))=1 ∧ carry g (L+1-(i+3))=1)) ∧
    carry j (i+4)=0 ∧ carry h (i+4)=1 ∧
    1≤r (i+4) ∧ (r (i+4)≤4 ∨ r (i+4)=9) ∧
    (j (i+3)=1 → r (i+4)=3 ∨ r (i+4)=4 ∨ r (i+4)=9) ∧
    ((r (i+4)=1 ∨ r (i+4)=2) → j (i+3)=5) := by
  have earlier := two_growth_earlier_cut L i j h g r p d positive (by omega)
    adJ adH adG adR adP growingJ zeroH growingG zeroR zeroP
    mapJ mapH mapG mapR mapP previousJ lowH farH previousG cut nine
  have keepEarlier := earlier
  rcases earlier with
    ⟨original,jSeventeen,jNine,hSeven,gSixteen,jLowTwo,jFarTwo,jFarThree,hFarThree⟩
  rcases original with
    ⟨rOne,rTwo,rThree,pZero,pOne,pTwo,pThree,lastCut,
      hHere,hNext,gSeven,gTwo,hLower,hUpper,hLowTwo,hFarTwo,jHere,jNext⟩

  have jLowThree : carry j (i+3)=1 := by
    have step := (folded_carry_transition j L (i+2)
      (by omega) adJ.2.2.2.1).1
    rw [show i+2+1=i+3 by omega,jNine,jLowTwo] at step
    exact step
  have hLowThree : carry h (i+3)=0 := by
    have step := (folded_carry_transition h (L+1) (i+2)
      (by omega) adH.2.2.2.1).1
    rw [show i+2+1=i+3 by omega,hSeven,hLowTwo] at step
    exact step
  have gLowTwoBit := carry_bounded g (L+1) adG.2.2.1 (i+2) (by omega)
  have gLowStep := (folded_carry_transition g (L+1) (i+2)
    (by omega) adG.2.2.2.1).1
  rw [show i+2+1=i+3 by omega,gSixteen] at gLowStep
  have gLowThree : carry g (i+3)=1 := by omega

  have jFarFourBit := carry_bounded j L adJ.2.2.1 (L-(i+4)) (by omega)
  have hFarFourBit := carry_bounded h (L+1) adH.2.2.1 (L+1-(i+4)) (by omega)
  have gFarThreeBit := carry_bounded g (L+1) adG.2.2.1 (L+1-(i+3)) (by omega)
  have gFarFourBit := carry_bounded g (L+1) adG.2.2.1 (L+1-(i+4)) (by omega)
  have jReverseThree := (folded_carry_transition j L (i+3)
    (by omega) adJ.2.2.2.1).2
  rw [jFarThree,show L-1-(i+3)=L-(i+4) by omega] at jReverseThree
  have hReverseThree := (folded_carry_transition h (L+1) (i+3)
    (by omega) adH.2.2.2.1).2
  rw [hFarThree,show L+1-1-(i+3)=L+1-(i+4) by omega] at hReverseThree
  have gReverseThree := (folded_carry_transition g (L+1) (i+3)
    (by omega) adG.2.2.2.1).2
  rw [show L+1-1-(i+3)=L+1-(i+4) by omega] at gReverseThree

  have emittedJThree := reuseNextStep[growing_emission]
    j L (i+3) adJ (by omega) (by omega) growingJ
  rw [mapJ (i+3) (by omega),jLowThree,jFarThree,
    show i+3-1=i+2 by omega,jNine] at emittedJThree
  have emittedHThree := folded_emission_no_overflow h (L+1) (i+3)
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH (i+3) (by omega),hLowThree,
    show L+1-1-(i+3)=L+1-(i+4) by omega] at emittedHThree
  simp only [Nat.add_zero] at emittedHThree
  have emittedGThree := reuseNextStep[growing_emission]
    g (L+1) (i+3) adG (by omega) (by omega) growingG
  rw [mapG (i+3) (by omega),rThree,gLowThree,
    show i+3-1=i+2 by omega,gSixteen] at emittedGThree
  have gThreeBound := adG.2.2.1 (i+3) (by omega)
  have gThreeCases : g (i+3)=2 ∨ g (i+3)=11 := by omega
  have nextCases := next_middle_nine_cases
    (j (i+3)) (carry j (L-(i+4)))
    (carry h (L+1-(i+4))) (carry g (L+1-(i+3)))
    (h (i+3)) (g (i+3))
    (adJ.2.2.1 (i+3) (by omega)) jFarFourBit hFarFourBit gFarThreeBit
    jReverseThree.symm emittedJThree hReverseThree.symm
    emittedHThree gThreeCases emittedGThree
  have keepCases := nextCases

  have jLowFourStep := (folded_carry_transition j L (i+3)
    (by omega) adJ.2.2.2.1).1
  rw [show i+3+1=i+4 by omega,jLowThree] at jLowFourStep
  have hLowFourStep := (folded_carry_transition h (L+1) (i+3)
    (by omega) adH.2.2.2.1).1
  rw [show i+3+1=i+4 by omega,hLowThree] at hLowFourStep
  have gLowFourStep := (folded_carry_transition g (L+1) (i+3)
    (by omega) adG.2.2.2.1).1
  rw [show i+3+1=i+4 by omega,gLowThree] at gLowFourStep
  have jLowFour : carry j (i+4)=0 := by
    rcases nextCases with left | right <;> omega
  have hLowFour : carry h (i+4)=1 := by
    rcases keepCases with left | right <;> omega
  have emittedGFour := reuseNextStep[growing_emission]
    g (L+1) (i+4) adG (by omega) (by omega) growingG
  rw [mapG (i+4) (by omega),show i+4-1=i+3 by omega] at emittedGFour
  have rNextPositive : 1≤r (i+4) := by
    rcases keepCases with left | right <;> omega
  have control := one_zero_cut_advance (L+2) (i+4) r p d
    (by omega) adR adP zeroR zeroP mapR mapP lastCut
  have smallCase :
      j (i+3)=1 → r (i+4)=3 ∨ r (i+4)=4 ∨ r (i+4)=9 := by
    intro jOne
    have hEleven : h (i+3)=11 := by
      rcases keepCases with left | right <;> omega
    have gTwoNext : g (i+3)=2 := by
      rcases keepCases with left | right <;> omega
    have hFarFour : carry h (L+1-(i+4))=0 := by
      rcases keepCases with left | right <;> omega
    have gLowFour : carry g (i+4)=0 := by omega
    have jFarFourBit := carry_bounded j L adJ.2.2.1 (L-(i+4)) (by omega)
    have emittedJFour := reuseNextStep[growing_emission]
      j L (i+4) adJ (by omega) room growingJ
    rw [mapJ (i+4) (by omega),jLowFour,
      show i+4-1=i+3 by omega,jOne] at emittedJFour
    have hNextPositive : 1≤h (i+4) := by omega
    have hFarFiveBit := carry_bounded h (L+1) adH.2.2.1
      (L+1-(i+5)) (by omega)
    have gFarFiveBit := carry_bounded g (L+1) adG.2.2.1
      (L+1-(i+5)) (by omega)
    have hReverseFour := (folded_carry_transition h (L+1) (i+4)
      (by omega) adH.2.2.2.1).2
    rw [hFarFour,show L+1-1-(i+4)=L+1-(i+5) by omega] at hReverseFour
    have gReverseFour := (folded_carry_transition g (L+1) (i+4)
      (by omega) adG.2.2.2.1).2
    rw [show L+1-1-(i+4)=L+1-(i+5) by omega] at gReverseFour
    have emittedHFour := folded_emission_no_overflow h (L+1) (i+4)
      (by omega) adH.2.2.2.1 zeroH
    rw [mapH (i+4) (by omega),hLowFour,
      show L+1-1-(i+4)=L+1-(i+5) by omega] at emittedHFour
    have rFour := emittedGFour
    rw [gLowFour,gTwoNext] at rFour
    simp only [Nat.add_zero] at rFour
    have lower := preceding_one_output_at_least_three
      (h (i+4)) (carry h (L+1-(i+5))) (g (i+4))
      (carry g (L+1-(i+4))) (carry g (L+1-(i+5))) (r (i+4))
      hNextPositive hFarFiveBit gFarFourBit gFarFiveBit
      hReverseFour.symm emittedHFour gReverseFour rFour
    omega
  have smallRequiresFive :
      (r (i+4)=1 ∨ r (i+4)=2) → j (i+3)=5 := by
    intro small
    rcases keepCases with left | right
    · have impossible := smallCase left.1
      omega
    · exact right.1
  exact ⟨keepEarlier,keepCases,jLowFour,hLowFour,rNextPositive,control.1,
    smallCase,smallRequiresFive⟩

#print axioms two_growth_next_step
end Direct196Overflow.COneAOneNextStep

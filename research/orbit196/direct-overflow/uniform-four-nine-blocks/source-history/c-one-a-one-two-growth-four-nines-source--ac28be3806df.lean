import Lean
import P196.Direct196Overflow.COneAOneTwoGrowthFourNines

/-!
SOURCE_ONLY_UNCOMPILED.
A further consequence of the SAME two-growth shared-cut history.
The earlier J and H rows recover ordinary/reflected carry values(1,0)
at i+2 using their OWN DIFFERENT widths L and L+1. J is still growing.
This is not a return to the nongrowing R/P hypothesis or a repeatable
descent argument.
-/
namespace Direct196Overflow.COneAOneEarlierCut
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneTwoGrowthFourNines
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseEarlierCut[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem middle_nine_forced
    (a b c j2 j3 z h w : Nat)
    (aCases : a=3 ∨ a=12) (bCases : b=8 ∨ b=17)
    (bc : c≤18) (j2Bit : j2≤1) (j3Bit : j3≤1)
    (lowZ : 7≤z) (highZ : z≤9) (hBit : h≤1)
    (reverseJ : j2=(c+j3)/10)
    (emitJ : z=(c+(b+a/10)/10)%10+(b+j2)%10)
    (reverseH : (z+h)/10=0)
    (emitH : w=(z+1)%10+(z+h)%10)
    (wCases : w=7 ∨ w=16) :
    b=17 ∧ c=9 ∧ j2=0 ∧ j3=0 ∧ z=7 ∧ h=1 ∧ w=16 ∧
      (b+a/10)/10=1 := by
  have hCase : z=7 ∧ h=1 ∧ w=16 := by omega
  rcases hCase with ⟨hz,hh,hw⟩
  have bSeventeen : b=17 := by omega
  have lowOne : (b+a/10)/10=1 := by omega
  have jTwoZero : j2=0 := by omega
  have cNine : c=9 := by omega
  have jThreeZero : j3=0 := by omega
  exact ⟨bSeventeen,cNine,jTwoZero,jThreeZero,hz,hh,hw,lowOne⟩

theorem two_growth_earlier_cut
    (L i : Nat) (j h g r p d : Nat → Nat)
    (positive : 0<i) (room : i+2<L)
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
    (r (i+1)=9 ∧ r (i+2)=9 ∧ r (i+3)=9 ∧
    p i=9 ∧ p (i+1)=9 ∧ p (i+2)=9 ∧ p (i+3)=9 ∧
    OneZeroCut (L+2) (i+4) r p ∧
    h i=3 ∧ h (i+1)=11 ∧ g i=7 ∧ g (i+1)=2 ∧
    7≤h (i+2) ∧ h (i+2)≤9 ∧
    carry h (i+2)=1 ∧ carry h (L+1-(i+2))=0 ∧
    (j i=3 ∨ j i=12) ∧ (j (i+1)=8 ∨ j (i+1)=17)) ∧
    j (i+1)=17 ∧ j (i+2)=9 ∧ h (i+2)=7 ∧ g (i+2)=16 ∧
    carry j (i+2)=1 ∧ carry j (L-(i+2))=0 ∧
    carry j (L-(i+3))=0 ∧ carry h (L+1-(i+3))=1 := by
  have original := two_growth_four_nines L i j h g r p d positive room adJ adH adG adR adP growingJ zeroH growingG zeroR zeroP mapJ mapH mapG mapR mapP previousJ lowH farH previousG cut nine
  have keepOriginal := original
  rcases original with
    ⟨rOne,rTwo,rThree,pZero,pOne,pTwo,pThree,lastCut,
      hHere,hNext,gSeven,gTwo,hLower,hUpper,hLowTwo,hFarTwo,jHere,jNext⟩
  have first := growing_paired_nine_advance (L+1) i g r p d
    positive (by omega) adG adR adP growingG zeroR zeroP mapG mapR mapP
    cut (Or.inr previousG) nine
  rcases first with ⟨_,_,_,cutTwo,_,_⟩
  have previousTwo : g (i+2-1)=2 ∨ g (i+2-1)=11 := by
    left
    simpa only [show i+2-1=i+1 by omega] using gTwo
  have second := growing_paired_nine_advance (L+1) (i+2) g r p d
    (by omega) (by omega) adG adR adP growingG zeroR zeroP
    mapG mapR mapP cutTwo previousTwo rTwo
  rcases second with ⟨_,_,_,_,gAfter,_⟩

  have jBeforeBit := carry_bounded j L adJ.2.2.1 (i-1) (by omega)
  have jBefore := (folded_carry_transition j L (i-1)
    (by omega) adJ.2.2.2.1).1
  rw [show i-1+1=i by omega,previousJ] at jBefore
  have jLowZero : carry j i=0 := by omega
  have jLowOne : carry j (i+1)=j i/10 := by
    change (j i+carry j i)/10=j i/10
    simp only [jLowZero,Nat.add_zero]
  have jLowTwo := (folded_carry_transition j L (i+1)
    (by omega) adJ.2.2.2.1).1
  rw [show i+1+1=i+2 by omega,jLowOne] at jLowTwo
  have jFarTwoBit := carry_bounded j L adJ.2.2.1 (L-(i+2)) (by omega)
  have jFarThreeBit := carry_bounded j L adJ.2.2.1 (L-(i+3)) (by omega)
  have jReverseTwo := (folded_carry_transition j L (i+2)
    room adJ.2.2.2.1).2
  rw [show L-1-(i+2)=L-(i+3) by omega] at jReverseTwo
  have emittedJ := reuseEarlierCut[growing_emission]
    j L (i+2) adJ (by omega) room growingJ
  rw [mapJ (i+2) (by omega),jLowTwo,
    show i+2-1=i+1 by omega] at emittedJ
  have hFarThreeBit := carry_bounded h (L+1) adH.2.2.1
    (L+1-(i+3)) (by omega)
  have hReverseTwo := (folded_carry_transition h (L+1) (i+2)
    (by omega) adH.2.2.2.1).2
  rw [hFarTwo,show L+1-1-(i+2)=L+1-(i+3) by omega] at hReverseTwo
  have emittedH := folded_emission_no_overflow h (L+1) (i+2)
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH (i+2) (by omega),hLowTwo,
    show L+1-1-(i+2)=L+1-(i+3) by omega] at emittedH
  have restored := middle_nine_forced
    (j i) (j (i+1)) (j (i+2))
    (carry j (L-(i+2))) (carry j (L-(i+3)))
    (h (i+2)) (carry h (L+1-(i+3))) (g (i+2))
    jHere jNext (adJ.2.2.1 (i+2) room)
    jFarTwoBit jFarThreeBit hLower hUpper hFarThreeBit
    jReverseTwo emittedJ hReverseTwo.symm emittedH gAfter
  rcases restored with ⟨jSeventeen,jNine,jFarZero,jFarNextZero,hSeven,hFarOne,gSixteen,jLow⟩
  have low : carry j (i+2)=1 := by omega
  exact ⟨keepOriginal,jSeventeen,jNine,hSeven,gSixteen,low,jFarZero,jFarNextZero,hFarOne⟩

#print axioms two_growth_earlier_cut
end Direct196Overflow.COneAOneEarlierCut

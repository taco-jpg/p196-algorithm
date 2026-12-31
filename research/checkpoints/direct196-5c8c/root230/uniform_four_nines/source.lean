import Lean
import P196.Direct196Overflow.COneAOneTwoGrowthArithmetic
import P196.Direct196Overflow.COneOnePairedNine

/-!
SOURCE_ONLY_UNCOMPILED.
Uniform shared-cut attachment for the SAME J→H→G→R→P→current rows.
The modes are growing/nongrowing/growing/nongrowing/nongrowing.
The hypotheses include J's preceding zero, H's two zero incoming carries,
G's preceding11, and the R/P one-zero cut. Four nines, not an unbounded
suffix or an actual-orbit exclusion, are the conclusion.
-/
namespace Direct196Overflow.COneAOneTwoGrowthFourNines
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneTwoGrowthArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseFourNines[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

theorem two_growth_four_nines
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
    r (i+1)=9 ∧ r (i+2)=9 ∧ r (i+3)=9 ∧
    p i=9 ∧ p (i+1)=9 ∧ p (i+2)=9 ∧ p (i+3)=9 ∧
    OneZeroCut (L+2) (i+4) r p ∧
    h i=3 ∧ h (i+1)=11 ∧ g i=7 ∧ g (i+1)=2 ∧
    7≤h (i+2) ∧ h (i+2)≤9 ∧
    carry h (i+2)=1 ∧ carry h (L+1-(i+2))=0 ∧
    (j i=3 ∨ j i=12) ∧ (j (i+1)=8 ∨ j (i+1)=17) := by
  have paired := growing_paired_nine_advance (L+1) i g r p d
    positive (by omega) adG adR adP growingG zeroR zeroP mapG mapR mapP
    cut (Or.inr previousG) nine
  rcases paired with ⟨rOne,pZero,pOne,cutTwo,gHere,gNext⟩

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
  have jFarZeroBit := carry_bounded j L adJ.2.2.1 (L-i) (by omega)
  have jFarOneBit := carry_bounded j L adJ.2.2.1 (L-(i+1)) (by omega)
  have jFarTwoBit := carry_bounded j L adJ.2.2.1 (L-(i+2)) (by omega)
  have jFarThreeBit := carry_bounded j L adJ.2.2.1 (L-(i+3)) (by omega)
  have jReverseZero := (folded_carry_transition j L i
    (by omega) adJ.2.2.2.1).2
  rw [show L-1-i=L-(i+1) by omega] at jReverseZero
  have jReverseOne := (folded_carry_transition j L (i+1)
    (by omega) adJ.2.2.2.1).2
  rw [show L-1-(i+1)=L-(i+2) by omega] at jReverseOne
  have jReverseTwo := (folded_carry_transition j L (i+2)
    room adJ.2.2.2.1).2
  rw [show L-1-(i+2)=L-(i+3) by omega] at jReverseTwo
  have emitJZero := reuseFourNines[growing_emission]
    j L i adJ positive (by omega) growingJ
  rw [mapJ i (by omega),jLowZero,previousJ] at emitJZero
  have emitX : h i=j i%10+carry j (L-i) := by omega
  have emitJOne := reuseFourNines[growing_emission]
    j L (i+1) adJ (by omega) (by omega) growingJ
  rw [mapJ (i+1) (by omega),jLowOne,show i+1-1=i by omega] at emitJOne
  have emitJTwo := reuseFourNines[growing_emission]
    j L (i+2) adJ (by omega) room growingJ
  rw [mapJ (i+2) (by omega),jLowTwo,show i+2-1=i+1 by omega] at emitJTwo

  have hLowOne : carry h (i+1)=h i/10 := by
    change (h i+carry h i)/10=h i/10
    simp only [lowH,Nat.add_zero]
  have hFarOneBit := carry_bounded h (L+1) adH.2.2.1 (L+1-(i+1)) (by omega)
  have hFarTwoBit := carry_bounded h (L+1) adH.2.2.1 (L+1-(i+2)) (by omega)
  have hFarThreeBit := carry_bounded h (L+1) adH.2.2.1 (L+1-(i+3)) (by omega)
  have hReverseZero := (folded_carry_transition h (L+1) i
    (by omega) adH.2.2.2.1).2
  rw [farH,show L+1-1-i=L+1-(i+1) by omega] at hReverseZero
  have hReverseOne := (folded_carry_transition h (L+1) (i+1)
    (by omega) adH.2.2.2.1).2
  rw [show L+1-1-(i+1)=L+1-(i+2) by omega] at hReverseOne
  have hReverseTwo := (folded_carry_transition h (L+1) (i+2)
    (by omega) adH.2.2.2.1).2
  rw [show L+1-1-(i+2)=L+1-(i+3) by omega] at hReverseTwo
  have emitHZero := folded_emission_no_overflow h (L+1) i
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH i (by omega),lowH,
    show L+1-1-i=L+1-(i+1) by omega] at emitHZero
  simp only [Nat.add_zero] at emitHZero
  have emitHOne := folded_emission_no_overflow h (L+1) (i+1)
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH (i+1) (by omega),hLowOne,
    show L+1-1-(i+1)=L+1-(i+2) by omega] at emitHOne

  have middle := delayed_zero_forces_middle
    (j i) (j (i+1)) (j (i+2))
    (carry j (L-i)) (carry j (L-(i+1)))
    (carry j (L-(i+2))) (carry j (L-(i+3)))
    (h i) (h (i+1)) (h (i+2))
    (carry h (L+1-(i+1))) (carry h (L+1-(i+2)))
    (carry h (L+1-(i+3))) (g i) (g (i+1))
    (adJ.2.2.1 i (by omega)) (adJ.2.2.1 (i+1) (by omega))
    (adJ.2.2.1 (i+2) room)
    jFarZeroBit jFarOneBit jFarTwoBit jFarThreeBit
    (adH.2.2.1 i (by omega)) (adH.2.2.1 (i+1) (by omega))
    (adH.2.2.1 (i+2) (by omega))
    hFarOneBit hFarTwoBit hFarThreeBit
    jReverseZero jReverseOne jReverseTwo emitX emitJOne emitJTwo
    hReverseZero.symm hReverseOne hReverseTwo emitHZero emitHOne gHere gNext
  rcases middle with
    ⟨hHere,hNext,gSeven,gTwo,hFarOne,hFarTwo,hLower,hUpper,jHere,jNext⟩
  have hLowStep := (folded_carry_transition h (L+1) (i+1)
    (by omega) adH.2.2.2.1).1
  rw [show i+1+1=i+2 by omega] at hLowStep
  have hLowTwo : carry h (i+2)=1 := by omega

  have gBeforeBit := carry_bounded g (L+1) adG.2.2.1 (i-1) (by omega)
  have gBefore := (folded_carry_transition g (L+1) (i-1)
    (by omega) adG.2.2.2.1).1
  rw [show i-1+1=i by omega,previousG] at gBefore
  have gLowZero : carry g i=1 := by omega
  have gLowFirst := (folded_carry_transition g (L+1) i
    (by omega) adG.2.2.2.1).1
  have gLowSecond := (folded_carry_transition g (L+1) (i+1)
    (by omega) adG.2.2.2.1).1
  rw [show i+1+1=i+2 by omega] at gLowSecond
  have gLowTwo : carry g (i+2)=0 := by omega

  have emitHTwo := folded_emission_no_overflow h (L+1) (i+2)
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH (i+2) (by omega),hLowTwo,
    show L+1-1-(i+2)=L+1-(i+3) by omega] at emitHTwo
  have gFarTwoBit := carry_bounded g (L+1) adG.2.2.1 (L+1-(i+2)) (by omega)
  have gFarThreeBit := carry_bounded g (L+1) adG.2.2.1 (L+1-(i+3)) (by omega)
  have gReverseTwo := (folded_carry_transition g (L+1) (i+2)
    (by omega) adG.2.2.2.1).2
  rw [show L+1-1-(i+2)=L+1-(i+3) by omega] at gReverseTwo
  have emitGTwo := reuseFourNines[growing_emission]
    g (L+1) (i+2) adG (by omega) (by omega) growingG
  rw [mapG (i+2) (by omega),gLowTwo,
    show i+2-1=i+1 by omega,gTwo] at emitGTwo
  simp only [Nat.add_zero] at emitGTwo
  have lowerR := next_output_at_least_eight
    (h (i+2)) (carry h (L+1-(i+3))) (g (i+2))
    (carry g (L+1-(i+2))) (carry g (L+1-(i+3))) (r (i+2))
    hLower hUpper hFarThreeBit gFarTwoBit gFarThreeBit
    (by omega) emitHTwo gReverseTwo emitGTwo

  have control := one_zero_cut_advance (L+2) (i+2) r p d
    (by omega) adR adP zeroR zeroP mapR mapP cutTwo
  have rTwo : r (i+2)=9 := by omega
  have previousTwo : g (i+2-1)=2 ∨ g (i+2-1)=11 := by
    left
    simpa only [show i+2-1=i+1 by omega] using gTwo
  have tail := growing_paired_nine_advance (L+1) (i+2) g r p d
    (by omega) (by omega) adG adR adP growingG zeroR zeroP
    mapG mapR mapP cutTwo previousTwo rTwo
  rcases tail with ⟨rThree,pTwo,pThree,lastCut,_,_⟩
  refine ⟨rOne,rTwo,?_,pZero,pOne,pTwo,?_,?_,hHere,hNext,gSeven,gTwo,
    hLower,hUpper,hLowTwo,hFarTwo,jHere,jNext⟩
  · simpa only [show i+2+1=i+3 by omega] using rThree
  · simpa only [show i+2+1=i+3 by omega] using pThree
  · simpa only [show i+2+2=i+4 by omega] using lastCut

#print axioms two_growth_four_nines
end Direct196Overflow.COneAOneTwoGrowthFourNines

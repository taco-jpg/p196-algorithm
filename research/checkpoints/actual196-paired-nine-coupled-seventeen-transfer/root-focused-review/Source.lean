import P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion

/-!
SOURCE_ONLY_UNCOMPILED. Arbitrary-index coupled transfer with all seven SAME maps.
The E0/0,F1/1,A1/0 profile with V17,Q8/17 has only a paired successor.
All scalar inversions reuse original contracts; no neutral alternative is assumed away.
-/
namespace P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep
open P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem paired_nine_seventeen_eight_seventeen_next
    (K i n : Nat) (Q A F E V U G O : Nat → Nat) (z : List Nat)
    (rows : CoupledSevenRows K Q A F E V U G O)
    (room : i+1<K)
    (state : PairedNineAt (K+2) (K+3) i U G)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (aligned : ∀ h,h<z.length → O (i+1+h)=z.getD h 0)
    (vSeventeen : V i=17) (qChoice : Q i=8 ∨ Q i=17)
    (ePorts : carry E (i+1)=0 ∧ carry E (K+1-(i+1))=0)
    (fPorts : carry F (i+1)=1 ∧ carry F (K+1-(i+1))=1)
    (aPorts : carry A (i+1)=1 ∧ carry A (K+1-(i+1))=0) :
    CoupledSevenRows K Q A F E V U G O ∧
    PairedNineAt (K+2) (K+3) i U G ∧ O (i+1)=9 ∧
    ∃ k tail, n=k+1 ∧
      tail ∈ ZeroGapBSecond.language k ZeroGapBSecond.State.s10 ∧ z=9::tail ∧
      (∀ h,h<tail.length → O (i+2+h)=tail.getD h 0) ∧
      PairedNineAt (K+2) (K+3) (i+1) U G ∧
      V (i+1)=1 ∧ E (i+1)=0 ∧ F (i+1)=9 ∧ A (i+1)=9 ∧
      carry E (i+2)=0 ∧ carry E (K+1-(i+2))=1 ∧
      carry F (i+2)=1 ∧ carry F (K+1-(i+2))=1 ∧
      carry A (i+2)=1 ∧ carry A (K+1-(i+2))=0 ∧
      carry V (i+2)=0 ∧
      ((Q (i+1)=1 ∧ carry Q (K-(i+1))=0 ∧ carry Q (i+2)=0) ∨
       (Q (i+1)=10 ∧ carry Q (K-(i+1))=1 ∧ carry Q (i+2)=1)) := by
  have originalRows := rows
  obtain ⟨adQ,adA,adF,adE,adV,adU,adG,
    growQ,flatA,flatF,flatE,growV,growU,flatG,
    mapQ,mapA,mapF,mapE,mapV,mapU,mapG⟩ := rows
  have shifted := paired_nine_growing_flat_grammar_step
    (K+2) (K+3) i n U G O z adU adG (by omega) growU flatG mapU mapG
    (by omega) state member aligned
  obtain ⟨headNine,k,tail,shorter,tailMember,zWord,alignedTail,nextState⟩ := shifted
  have uChoice : U (i+1)=9 ∨ U (i+1)=14 := by
    rcases nextState with paired | neutral
    · exact Or.inl paired.1
    · exact Or.inr neutral.1
  have vLowBit := carry_bounded V (K+1) adV.2.2.1 i (by omega)
  have vLowNext : carry V (i+1)=1 := by
    change (V i+carry V i)/10=1
    rw [vSeventeen]
    omega
  have vHighBit := carry_bounded V (K+1) adV.2.2.1 (K+1-(i+1)) (by omega)
  have vFollowingBit := carry_bounded V (K+1) adV.2.2.1 (K+1-(i+2)) (by omega)
  have vBound := adV.2.2.1 (i+1) (by omega)
  have vReverse := (folded_carry_transition V (K+1) (i+1) (by omega) adV.2.2.2.1).2
  rw [show K+1-1-(i+1)=K+1-(i+2) by omega] at vReverse
  have vGrowing := pairedNineGrowing[growing_row]
    (K+1) (K+2) V U adV (by omega) growV mapV (i+1) (by omega) (by omega)
  rw [show i+1-1=i by omega,vLowNext,vSeventeen] at vGrowing
  have vChoices : V (i+1)=1 ∨ V (i+1)=6 ∨ V (i+1)=10 ∨ V (i+1)=15 := by
    have highChoice : carry V (K+1-(i+1))=0 ∨ carry V (K+1-(i+1))=1 := by omega
    rcases highChoice with zero | one
    · rw [zero] at vGrowing
      change U (i+1)=(V (i+1)+1)%10+7 at vGrowing
      rcases uChoice with nine | fourteen <;> omega
    · rw [one] at vGrowing
      change U (i+1)=(V (i+1)+1)%10+8 at vGrowing
      rcases uChoice with nine | fourteen <;> omega
  have qHighBit := carry_bounded Q K adQ.2.2.1 (K-(i+1)) (by omega)
  have qHighChoice : carry Q (K-(i+1))=0 ∨ carry Q (K-(i+1))=1 := by omega
  have qGrowing := pairedNineGrowing[growing_row]
    K (K+1) Q A adQ (by omega) growQ mapQ (i+1) (by omega) room
  rw [show i+1-1=i by omega] at qGrowing
  have aLower : 7≤A (i+1) := by
    rcases qChoice with eight | seventeen
    · rw [eight] at qGrowing
      rcases qHighChoice with zero | one
      · rw [zero] at qGrowing
        change A (i+1)=(Q (i+1)+carry Q (i+1))%10+8 at qGrowing
        omega
      · rw [one] at qGrowing
        change A (i+1)=(Q (i+1)+carry Q (i+1))%10+9 at qGrowing
        omega
    · rw [seventeen] at qGrowing
      rcases qHighChoice with zero | one
      · rw [zero] at qGrowing
        change A (i+1)=(Q (i+1)+carry Q (i+1))%10+7 at qGrowing
        omega
      · rw [one] at qGrowing
        change A (i+1)=(Q (i+1)+carry Q (i+1))%10+8 at qGrowing
        omega
  have eCell := pairedNineOriginal[ng_cell] E (K+1) (i+1) 0 0 (V (i+1))
    adE (by omega) flatE ePorts.1 ePorts.2 (mapE (i+1) (by omega))
  obtain ⟨eValue,eNextReverse,eNextLow⟩ :=
    pairedNineOriginal[ng_old_inverse] (E (i+1)) 0 0 (V (i+1))
      (carry E (i+2)) (carry E (K+1-(i+2)))
      eCell (by omega) (by omega) (by omega) (by decide)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] at eValue
  have fCell := pairedNineOriginal[ng_cell] F (K+1) (i+1) 1 1 (E (i+1))
    adF (by omega) flatF fPorts.1 fPorts.2 (mapF (i+1) (by omega))
  have aCell := pairedNineOriginal[ng_cell] A (K+1) (i+1) 1 0 (F (i+1))
    adA (by omega) flatA aPorts.1 aPorts.2 (mapA (i+1) (by omega))
  have vOne : V (i+1)=1 := by
    apply Classical.byContradiction
    intro notOne
    have eBounds : 3≤E (i+1) ∧ E (i+1)≤7 := by omega
    obtain ⟨fValue,_fNextReverse,_fNextLow⟩ :=
      pairedNineOriginal[ng_old_inverse] (F (i+1)) 1 1 (E (i+1))
        (carry F (i+2)) (carry F (K+1-(i+2)))
        fCell (by omega) (by omega) (by omega) (by decide)
    simp only [Nat.mul_one] at fValue
    have fBounds : 11≤F (i+1) ∧ F (i+1)≤13 := by omega
    obtain ⟨aValue,_aNextReverse,_aNextLow⟩ :=
      pairedNineOriginal[ng_old_inverse] (A (i+1)) 1 0 (F (i+1))
        (carry A (i+2)) (carry A (K+1-(i+2)))
        aCell (by omega) (by omega) (by omega) (by decide)
    simp only [Nat.mul_zero,Nat.zero_add] at aValue
    have aSmall : A (i+1)≤6 := by omega
    omega
  have eZero : E (i+1)=0 := by omega
  have eLowZero : carry E (i+2)=0 := eNextLow
  have eRefOne : carry E (K+1-(i+2))=1 := by omega
  have fZeroCell : pairedNineOriginal[NgCell] (F (i+1)) 1 1 0
      (carry F (i+2)) (carry F (K+1-(i+2))) := by
    simpa only [eZero] using fCell
  obtain ⟨fNine,fLow,fHigh⟩ :=
    pairedNineOriginal[ng_one_one_zero] (F (i+1))
      (carry F (i+2)) (carry F (K+1-(i+2))) fZeroCell
  rw [fNine] at aCell
  obtain ⟨aBound,aLowBit,aHighBit,aLowEq,aHighEq,aBalance⟩ := aCell
  have aNine : A (i+1)=9 := by omega
  have aLowOne : carry A (i+2)=1 := by omega
  have aRefZero : carry A (K+1-(i+2))=0 := by omega
  have vHighZero : carry V (K+1-(i+1))=0 := by omega
  have uNine : U (i+1)=9 := by
    rw [vOne,vHighZero] at vGrowing
    change U (i+1)=9 at vGrowing
    exact vGrowing
  have nextPaired : PairedNineAt (K+2) (K+3) (i+1) U G := by
    rcases nextState with paired | neutral
    · exact paired
    · have := neutral.1
      omega
  have vLowFollowing : carry V (i+2)=0 := by
    change (V (i+1)+carry V (i+1))/10=0
    rw [vOne,vLowNext]
    rfl
  have qBound := adQ.2.2.1 (i+1) room
  have qLowBit := carry_bounded Q K adQ.2.2.1 i (by omega)
  have qFollowingBit := carry_bounded Q K adQ.2.2.1 (K-(i+2)) (by omega)
  have qReverse := (folded_carry_transition Q K (i+1) room adQ.2.2.2.1).2
  rw [show K-1-(i+1)=K-(i+2) by omega] at qReverse
  have qLowEq : carry Q (i+1)=(Q i+carry Q i)/10 := rfl
  have qLowFollowingEq :
      carry Q (i+2)=(Q (i+1)+carry Q (i+1))/10 := rfl
  have qData :
      (Q (i+1)=1 ∧ carry Q (K-(i+1))=0 ∧ carry Q (i+2)=0) ∨
      (Q (i+1)=10 ∧ carry Q (K-(i+1))=1 ∧ carry Q (i+2)=1) := by
    rw [aNine] at qGrowing
    rcases qChoice with eight | seventeen
    · have lowZero : carry Q (i+1)=0 := by omega
      rw [eight,lowZero] at qGrowing
      rcases qHighChoice with zero | one
      · rw [zero] at qGrowing
        change 9=Q (i+1)%10+8 at qGrowing
        left
        refine ⟨?_,zero,?_⟩ <;> omega
      · rw [one] at qGrowing
        change 9=Q (i+1)%10+9 at qGrowing
        right
        refine ⟨?_,one,?_⟩ <;> omega
    · have lowOne : carry Q (i+1)=1 := by omega
      rw [seventeen,lowOne] at qGrowing
      rcases qHighChoice with zero | one
      · rw [zero] at qGrowing
        change 9=(Q (i+1)+1)%10+7 at qGrowing
        left
        refine ⟨?_,zero,?_⟩ <;> omega
      · rw [one] at qGrowing
        change 9=(Q (i+1)+1)%10+8 at qGrowing
        right
        refine ⟨?_,one,?_⟩ <;> omega
  exact ⟨originalRows,state,headNine,k,tail,shorter,tailMember,zWord,alignedTail,
    nextPaired,vOne,eZero,fNine,aNine,eLowZero,eRefOne,fLow,fHigh,
    aLowOne,aRefZero,vLowFollowing,qData⟩

#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.paired_nine_seventeen_eight_seventeen_next

end P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer

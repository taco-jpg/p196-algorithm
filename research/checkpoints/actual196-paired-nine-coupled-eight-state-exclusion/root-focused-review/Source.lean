import P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep

/-!
SOURCE_ONLY_UNCOMPILED.
This arbitrary-index composition uses all seven SAME bounded maps and the literal
finite s10 suffix. It eliminates the V=8,Q=7/16 profile with the true next
E0/1,F1/0,A1/0 inlets. The paired-nine local theorem retains both successors;
neither its neutral branch nor any actual history premise is discarded.
All scalar inversions below call the original ng_old_inverse contract.
-/
namespace P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def CoupledSevenRows (K : Nat) (Q A F E V U G O : Nat → Nat) : Prop :=
  Admissible K Q ∧ Admissible (K+1) A ∧ Admissible (K+1) F ∧
  Admissible (K+1) E ∧ Admissible (K+1) V ∧
  Admissible (K+2) U ∧ Admissible (K+3) G ∧
  carry Q K=1 ∧ carry A (K+1)=0 ∧ carry F (K+1)=0 ∧
  carry E (K+1)=0 ∧ carry V (K+1)=1 ∧ carry U (K+2)=1 ∧
  carry G (K+3)=0 ∧
  (∀ h,h<K+1 → nextColumns Q K h=A h) ∧
  (∀ h,h<K+1 → nextColumns A (K+1) h=F h) ∧
  (∀ h,h<K+1 → nextColumns F (K+1) h=E h) ∧
  (∀ h,h<K+1 → nextColumns E (K+1) h=V h) ∧
  (∀ h,h<K+2 → nextColumns V (K+1) h=U h) ∧
  (∀ h,h<K+3 → nextColumns U (K+2) h=G h) ∧
  (∀ h,h<K+3 → nextColumns G (K+3) h=O h)

theorem paired_nine_eight_seven_sixteen_impossible
    (K i n : Nat) (Q A F E V U G O : Nat → Nat) (z : List Nat)
    (rows : CoupledSevenRows K Q A F E V U G O)
    (room : i+1<K)
    (state : PairedNineAt (K+2) (K+3) i U G)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (aligned : ∀ h,h<z.length → O (i+1+h)=z.getD h 0)
    (vEight : V i=8) (qChoice : Q i=7 ∨ Q i=16)
    (ePorts : carry E (i+1)=0 ∧ carry E (K+1-(i+1))=1)
    (fPorts : carry F (i+1)=1 ∧ carry F (K+1-(i+1))=0)
    (aPorts : carry A (i+1)=1 ∧ carry A (K+1-(i+1))=0) : False := by
  obtain ⟨adQ,adA,adF,adE,adV,adU,adG,
    growQ,flatA,flatF,flatE,growV,growU,flatG,
    mapQ,mapA,mapF,mapE,mapV,mapU,mapG⟩ := rows
  have shifted := paired_nine_growing_flat_grammar_step
    (K+2) (K+3) i n U G O z adU adG (by omega) growU flatG mapU mapG
    (by omega) state member aligned
  obtain ⟨_k,_tail,_shorter,_tailMember,_word,_aligned,nextState⟩ := shifted.2
  have uChoice : U (i+1)=9 ∨ U (i+1)=14 := by
    rcases nextState with paired | neutral
    · exact Or.inl paired.1
    · exact Or.inr neutral.1
  have vLowBit := carry_bounded V (K+1) adV.2.2.1 i (by omega)
  have vLowNext : carry V (i+1)=0 := by
    change (V i+carry V i)/10=0
    rw [vEight]
    omega
  have vHighBit := carry_bounded V (K+1) adV.2.2.1 (K+1-(i+1)) (by omega)
  have vFollowingBit := carry_bounded V (K+1) adV.2.2.1 (K+1-(i+2)) (by omega)
  have vBound := adV.2.2.1 (i+1) (by omega)
  have vReverse := (folded_carry_transition V (K+1) (i+1) (by omega) adV.2.2.2.1).2
  rw [show K+1-1-(i+1)=K+1-(i+2) by omega] at vReverse
  have vGrowing := pairedNineGrowing[growing_row]
    (K+1) (K+2) V U adV (by omega) growV mapV (i+1) (by omega) (by omega)
  rw [show i+1-1=i by omega,vLowNext,vEight] at vGrowing
  have delaySmall : 8+carry V (K+1-(i+1))<10 := by omega
  rw [Nat.mod_eq_of_lt delaySmall] at vGrowing
  have vChoices : V (i+1)=1 ∨ V (i+1)=6 ∨ V (i+1)=10 ∨ V (i+1)=15 := by
    rcases uChoice with nine | fourteen <;> omega
  have eCell := pairedNineOriginal[ng_cell] E (K+1) (i+1) 0 1 (V (i+1))
    adE (by omega) flatE ePorts.1 ePorts.2 (mapE (i+1) (by omega))
  obtain ⟨eValue,_eNextReverse,_eNextLow⟩ :=
    pairedNineOriginal[ng_old_inverse] (E (i+1)) 0 1 (V (i+1))
      (carry E (i+2)) (carry E (K+1-(i+2)))
      eCell (by omega) (by omega) (by omega) (by decide)
  simp only [Nat.mul_one,Nat.sub_zero] at eValue
  have eBounds : 10≤E (i+1) ∧ E (i+1)≤17 := by omega
  have fCell := pairedNineOriginal[ng_cell] F (K+1) (i+1) 1 0 (E (i+1))
    adF (by omega) flatF fPorts.1 fPorts.2 (mapF (i+1) (by omega))
  obtain ⟨fValue,_fNextReverse,_fNextLow⟩ :=
    pairedNineOriginal[ng_old_inverse] (F (i+1)) 1 0 (E (i+1))
      (carry F (i+2)) (carry F (K+1-(i+2)))
      fCell (by omega) (by omega) (by omega) (by decide)
  simp only [Nat.mul_zero,Nat.zero_add] at fValue
  have fBounds : 4≤F (i+1) ∧ F (i+1)≤8 := by omega
  have aCell := pairedNineOriginal[ng_cell] A (K+1) (i+1) 1 0 (F (i+1))
    adA (by omega) flatA aPorts.1 aPorts.2 (mapA (i+1) (by omega))
  obtain ⟨aValue,_aNextReverse,_aNextLow⟩ :=
    pairedNineOriginal[ng_old_inverse] (A (i+1)) 1 0 (F (i+1))
      (carry A (i+2)) (carry A (K+1-(i+2)))
      aCell (by omega) (by omega) (by omega) (by decide)
  simp only [Nat.mul_zero,Nat.zero_add] at aValue
  have aSmall : A (i+1)≤3 := by omega
  have qHighBit := carry_bounded Q K adQ.2.2.1 (K-(i+1)) (by omega)
  have qHighChoice : carry Q (K-(i+1))=0 ∨ carry Q (K-(i+1))=1 := by omega
  have qGrowing := pairedNineGrowing[growing_row]
    K (K+1) Q A adQ (by omega) growQ mapQ (i+1) (by omega) room
  rw [show i+1-1=i by omega] at qGrowing
  rcases qChoice with seven | sixteen
  · rw [seven] at qGrowing
    rcases qHighChoice with zero | one
    · rw [zero] at qGrowing
      change A (i+1)=(Q (i+1)+carry Q (i+1))%10+7 at qGrowing
      omega
    · rw [one] at qGrowing
      change A (i+1)=(Q (i+1)+carry Q (i+1))%10+8 at qGrowing
      omega
  · rw [sixteen] at qGrowing
    rcases qHighChoice with zero | one
    · rw [zero] at qGrowing
      change A (i+1)=(Q (i+1)+carry Q (i+1))%10+6 at qGrowing
      omega
    · rw [one] at qGrowing
      change A (i+1)=(Q (i+1)+carry Q (i+1))%10+7 at qGrowing
      omega

#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.CoupledSevenRows
#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.paired_nine_eight_seven_sixteen_impossible

end P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion

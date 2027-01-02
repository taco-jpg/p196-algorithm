namespace P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep
open P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion

set_option autoImplicit false
set_option Elab.async false

example (K : Nat) (Q A F E V U G O : Nat → Nat) : CoupledSevenRows K Q A F E V U G O ↔
    (Admissible K Q ∧ Admissible (K+1) A ∧ Admissible (K+1) F ∧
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
  (∀ h,h<K+3 → nextColumns G (K+3) h=O h)) := Iff.rfl

#check P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.CoupledSevenRows
#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.CoupledSevenRows

example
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
  exact P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.paired_nine_eight_seven_sixteen_impossible K i n Q A F E V U G O z rows room state member aligned vEight qChoice ePorts fPorts aPorts

#check P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.paired_nine_eight_seven_sixteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.paired_nine_eight_seven_sixteen_impossible

end P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion.FullAudit

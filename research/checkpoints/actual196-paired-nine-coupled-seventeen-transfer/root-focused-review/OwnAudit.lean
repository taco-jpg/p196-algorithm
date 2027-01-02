namespace P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep
open P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion
open P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer

set_option autoImplicit false
set_option Elab.async false

theorem original_one_one_zero (x a b : Nat)
    (h : pairedNineOriginal[NgCell] x 1 1 0 a b) : x=9 ∧ a=1 ∧ b=1 :=
  pairedNineOriginal[ng_one_one_zero] x a b h

example (x a b : Nat)
    (h : pairedNineOriginal[NgCell] x 1 1 0 a b) : x=9 ∧ a=1 ∧ b=1 := original_one_one_zero x a b h

#check P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.FullAudit.original_one_one_zero
#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.FullAudit.original_one_one_zero

example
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
  exact P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.paired_nine_seventeen_eight_seventeen_next K i n Q A F E V U G O z rows room state member aligned vSeventeen qChoice ePorts fPorts aPorts

#check P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.paired_nine_seventeen_eight_seventeen_next
#print axioms P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.paired_nine_seventeen_eight_seventeen_next

end P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer.FullAudit

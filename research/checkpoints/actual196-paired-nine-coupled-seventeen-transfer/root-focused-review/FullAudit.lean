import P196.Actual196NongrowthAdjacency.PairedNineCoupledSeventeenTransfer
import P196.Actual196NongrowthAdjacency.PairedNineCoupledEightStateExclusion
import P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep
import Lean.PrivateName

namespace P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow)
open Direct196Overflow.ZeroGapBSecond
open P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep

set_option autoImplicit false
set_option Elab.async false

example (W L i : Nat) (U G : Nat → Nat) : PairedNineAt W L i U G ↔
    (U i=9 ∧ G i=9 ∧
  carry U (i+1)=0 ∧ carry U (W-(i+1))=1 ∧
  carry G (i+1)=1 ∧ carry G (L-(i+1))=0) := Iff.rfl

#check P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.PairedNineAt
#print axioms P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.PairedNineAt

example (W L i : Nat) (U G F : Nat → Nat) : NeutralFourEscapeAt W L i U G F ↔
    (U i=14 ∧ G i=4 ∧
  carry U (i+1)=1 ∧ carry U (W-(i+1))=0 ∧
  carry G (i+1)=0 ∧ carry G (L-(i+1))=0 ∧
  U (i+1)=9 ∧ G (i+1)=4 ∧ F (i+1)=9 ∧
  carry U (i+2)=1 ∧ carry U (W-(i+2))=0 ∧
  carry G (i+2)=0 ∧ carry G (L-(i+2))=1) := Iff.rfl

#check P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.NeutralFourEscapeAt
#print axioms P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.NeutralFourEscapeAt

example
    (W L i n : Nat) (U G F : Nat → Nat) (z : List Nat)
    (adU : Admissible W U) (adG : Admissible L G)
    (width : W+1=L) (growU : carry U W=1) (flatG : carry G L=0)
    (mapU : ∀ h,h<L → nextColumns U W h=G h)
    (mapG : ∀ h,h<L → nextColumns G L h=F h)
    (room : i+2<W)
    (state : PairedNineAt W L i U G)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (aligned : ∀ h,h<z.length → F (i+1+h)=z.getD h 0) :
    F (i+1)=9 ∧
    ∃ k tail, n=k+1 ∧
      tail ∈ ZeroGapBSecond.language k ZeroGapBSecond.State.s10 ∧
      z=9::tail ∧
      (∀ h,h<tail.length → F (i+2+h)=tail.getD h 0) ∧
      (PairedNineAt W L (i+1) U G ∨
       NeutralFourEscapeAt W L (i+1) U G F) := by
  exact P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.paired_nine_growing_flat_grammar_step W L i n U G F z adU adG width growU flatG mapU mapG room state member aligned

#check P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.paired_nine_growing_flat_grammar_step
#print axioms P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.paired_nine_growing_flat_grammar_step

end P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.FullAudit

namespace P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.ImportedAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow)
open Direct196Overflow.ZeroGapBSecond

set_option autoImplicit false
set_option Elab.async false

abbrev NgCell (x lo hi y a b : Nat) : Prop :=
  pairedNineOriginal[NgCell] x lo hi y a b

example (x lo hi y a b : Nat) : NgCell x lo hi y a b ↔
    (x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
      a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
      y + 10 * (a + hi) = 2 * x + lo + b) := Iff.rfl

#check NgCell
#print axioms NgCell

theorem imported_contract_1
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  exact pairedNineOriginal[ng_cell] p L i lo hi y ha hfit hng hl hh hy

#check imported_contract_1
#print axioms imported_contract_1

theorem imported_contract_2
    (x lo hi y a b : Nat) (h : NgCell x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi := by
  exact pairedNineOriginal[ng_old_inverse] x lo hi y a b h positive bound notNine lobit

#check imported_contract_2
#print axioms imported_contract_2

theorem imported_contract_3 (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact pairedNineGrowing[growing_row] K W S P admissible width growing mapped i positive room

#check imported_contract_3
#print axioms imported_contract_3

theorem imported_contract_4 (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact @DecimalDigits.carry_bounded q L hq

#check imported_contract_4
#print axioms imported_contract_4

theorem imported_contract_5 (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact @FoldedDecimal.folded_carry_transition q L i hi hs

#check imported_contract_5
#print axioms imported_contract_5

theorem imported_contract_6 (m : Nat) (s : State) (w : List Nat)
    (hw : w ∈ language m s) :
    NoOverflow (List.replicate m 9 ++ [15,5]) w (low s) (high s) := by
  exact @Direct196Overflow.ZeroGapBSecond.language_sound m s w hw

#check imported_contract_6
#print axioms imported_contract_6

theorem imported_contract_7 {p s : List Nat} {x y : Nat}
    (h : NoOverflow p s x y) : s.length = p.length := by
  exact @SevenColumn.NoOverflow.length_eq p s x y h

#check imported_contract_7
#print axioms imported_contract_7

theorem imported_contract_8
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10) :
    (z.getD 0 0=4 ∧ (z.getD 1 0=4 ∨ z.getD 1 0=7)) ∨
      (z.getD 0 0=7 ∧ z.getD 1 0=2) ∨ z.getD 0 0=9 := by
  exact pairedNineGrammar[grammar_ten_state_following] n z member

#check imported_contract_8
#print axioms imported_contract_8

theorem imported_contract_9
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    ∃ k tail, n=k+1 ∧
      tail ∈ ZeroGapBSecond.language k ZeroGapBSecond.State.s10 ∧ z=9::tail := by
  exact pairedNineTail[grammar_nine_tail] n z member nine

#check imported_contract_9
#print axioms imported_contract_9

example (q : Nat → Nat) (L : Nat) (hq : ∀ i,i<L → q i≤18)
    (i : Nat) (room : i≤L) : carry q i≤1 := by
  exact DecimalDigits.carry_bounded q L hq i room

example (q : Nat → Nat) : Nat → Nat := @DecimalDigits.carry q
#check DecimalDigits.carry
#print axioms DecimalDigits.carry

example (q : Nat → Nat) (L : Nat) (i : Nat) : Nat := @FoldedDecimal.nextColumns q L i
#check FoldedDecimal.nextColumns
#print axioms FoldedDecimal.nextColumns

example (L : Nat) (q : Nat → Nat) : Prop := @FoldedDecimal.Admissible L q
#check FoldedDecimal.Admissible
#print axioms FoldedDecimal.Admissible

example : Type := Direct196Overflow.ZeroGapBSecond.State
#check Direct196Overflow.ZeroGapBSecond.State
#print axioms Direct196Overflow.ZeroGapBSecond.State

example : State → Nat := @Direct196Overflow.ZeroGapBSecond.low
#check Direct196Overflow.ZeroGapBSecond.low
#print axioms Direct196Overflow.ZeroGapBSecond.low

example : State → Nat := @Direct196Overflow.ZeroGapBSecond.high
#check Direct196Overflow.ZeroGapBSecond.high
#print axioms Direct196Overflow.ZeroGapBSecond.high

example : State → List (Nat × State) := @Direct196Overflow.ZeroGapBSecond.edges
#check Direct196Overflow.ZeroGapBSecond.edges
#print axioms Direct196Overflow.ZeroGapBSecond.edges

example : State → List Nat := @Direct196Overflow.ZeroGapBSecond.suffix
#check Direct196Overflow.ZeroGapBSecond.suffix
#print axioms Direct196Overflow.ZeroGapBSecond.suffix

example : Nat → State → List (List Nat) := @Direct196Overflow.ZeroGapBSecond.language
#check Direct196Overflow.ZeroGapBSecond.language
#print axioms Direct196Overflow.ZeroGapBSecond.language

example (a x : Nat) : Nat := @SevenColumn.carry a x
#check SevenColumn.carry
#print axioms SevenColumn.carry

example : List Nat → List Nat → Nat → Nat → Prop := @SevenColumn.NoOverflow
#check SevenColumn.NoOverflow
#print axioms SevenColumn.NoOverflow

end P196.Actual196NongrowthAdjacency.PairedNineGrowingFlatGrammarStep.ImportedAudit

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

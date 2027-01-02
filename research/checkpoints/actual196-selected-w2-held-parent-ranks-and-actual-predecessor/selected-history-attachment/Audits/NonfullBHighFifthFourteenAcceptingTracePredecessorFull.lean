import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor







open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneSmallNineAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeEighteenBitRestriction
open P196.Actual196NongrowthAdjacency.NonfullBLargeEighteenTerminalFifth
open P196.Actual196NongrowthAdjacency.NonfullBLargeTerminalNextRestriction
open P196.Actual196NongrowthAdjacency.TenFiveNineOneNineZeroExclusion
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected

set_option autoImplicit false
set_option Elab.async false

open SevenColumn (NoOverflow OverflowTail lowDigit)
open P196.Actual196NongrowthAdjacency.NonfullBFourthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFourthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBFifthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBHighThirdGrowingRestriction
open P196.Actual196NongrowthAdjacency.NineSeventeenTenEightGrowingHistory
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open Actual196OneGrowthFirstHitSeventeenBoundary

open P196.Actual196NongrowthAdjacency.NonfullBLargeOneBitRestriction

open P196.Actual196NongrowthAdjacency.NonfullBLargeFifthBranchRestriction

open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling

namespace P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.Audit

macro "nonfullSeventhOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private abbrev NgCell (x lo hi y a b : Nat) : Prop :=
  nonfullLargeOneCell[NgCell] x lo hi y a b

private theorem imported_grammar_zero_state_head
    (m : Nat) (w : List Nat)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s00) :
    w.getD 0 0=4 ∨ w.getD 0 0=7 := by
  exact nonfullSeventhOwn[grammar_zero_state_head] m w member

#check imported_grammar_zero_state_head
#print axioms imported_grammar_zero_state_head

private theorem imported_grammar_after_two_nines_four_tail
    (m : Nat) (w : List Nat) (room : 4≤m)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (firstNine : w.getD 1 0=9) (secondNine : w.getD 2 0=9)
    (four : w.getD 3 0=4) : w.getD 4 0=4 ∨ w.getD 4 0=7 := by
  exact nonfullSeventhOwn[grammar_after_two_nines_four_tail] m w room member firstNine secondNine four

#check imported_grammar_after_two_nines_four_tail
#print axioms imported_grammar_after_two_nines_four_tail

private theorem imported_supplied_sixth_four_impossible
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (four : columnSum f L 5=4) : False := by
  exact nonfullSeventhOwn[supplied_sixth_four_impossible] t L m d e f g u v sixth four

#check imported_supplied_sixth_four_impossible
#print axioms imported_supplied_sixth_four_impossible

private theorem imported_backward_one_zero_sixth_values
    (k V E F A el er fl fr al ar : Nat) (kBit : k<2)
    (first : nonfullLargeOneCell[NgCell] E 0 ((1+9*k)%2) V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 (((1+9*k)/2)%2) E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar)
    (values : V=8 ∨ V=17) : A=13+2*k ∨ A=14+2*k := by
  exact nonfullSeventhOwn[backward_one_zero_sixth_values] k V E F A el er fl fr al ar kBit first second third values

#check imported_backward_one_zero_sixth_values
#print axioms imported_backward_one_zero_sixth_values

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v) :
    columnSum f L 5=9 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_second_sixth_nine
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_second_sixth_nine

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (nine : columnSum f L 5=9)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    columnSum g L 5=9 ∧ columnSum u (L-1) 5=9 ∧
    DecimalDigits.carry (columnSum g L) 6=1 ∧
    DecimalDigits.carry (columnSum g L) (L-6)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 6=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-6)=1 ∧
    columnSum v (L-2) 5=
      8+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-5) ∧
    DecimalDigits.carry (columnSum v (L-2)) 6=
      DecimalDigits.carry (columnSum v (L-2)) (L-2-5) ∧
    (columnSum v (L-2) 5=8 ∨ columnSum v (L-2) 5=17) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_low_fifth_sixth_ports t L m d e f g u v sixth nine lowFifth

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_low_fifth_sixth_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_low_fifth_sixth_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0) :
    columnSum e9 J 5=
      6+DecimalDigits.carry (columnSum v (L-2)) (L-2-4)+
        9*DecimalDigits.carry (columnSum e9 J) (J-5) ∨
    columnSum e9 J 5=
      7+DecimalDigits.carry (columnSum v (L-2)) (L-2-4)+
        9*DecimalDigits.carry (columnSum e9 J) (J-5) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_one_zero_source_sixth t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_one_zero_source_sixth
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_one_zero_source_sixth

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBSeventhHistory t L m d e f g u v ↔
    (NonfullBLargeFifthBranchHistory t L m d e f g u v) ∧
    (columnSum f L 5=9) ∧
    (columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) →
    columnSum g L 5=9 ∧ columnSum u (L-1) 5=9 ∧
    DecimalDigits.carry (columnSum g L) 6=1 ∧
    DecimalDigits.carry (columnSum g L) (L-6)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 6=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-6)=1 ∧
    columnSum v (L-2) 5=
      8+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-5) ∧
    DecimalDigits.carry (columnSum v (L-2)) 6=
      DecimalDigits.carry (columnSum v (L-2)) (L-2-5) ∧
    (columnSum v (L-2) 5=8 ∨ columnSum v (L-2) 5=17)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.second_sixth,h.low_fifth⟩
  · rintro ⟨previous,second_sixth,low_fifth⟩
    exact ⟨previous,second_sixth,low_fifth⟩

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (previous : NonfullBLargeFifthBranchHistory t L m d e f g u v) :
    NonfullBSeventhHistory t L m d e f g u v := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.refine_supplied_nonfull_B_seventh t L m d e f g u v previous

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.refine_supplied_nonfull_B_seventh
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.refine_supplied_nonfull_B_seventh

example
    (t L : Nat) (d : Nat → Nat)
    (late : 110≤t)
    (can : Canonical (orbit 196 t) d L)
    (noEarlier : ∀ s,s≤t → ¬ Palindrome (orbit 196 s))
    (nextPalindrome : Palindrome (orbit 196 (t+1)))
    (grow : DecimalDigits.carry (columnSum d L) L=1)
    (nonfull : Direct196Nongrowth.EntryFrontier.NonfullB t L d) :
    ∃ m e f g u v, NonfullBSeventhHistory t L m d e f g u v := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.nonfull_B_seventh_history t L d late can noEarlier nextPalindrome grow nonfull

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.nonfull_B_seventh_history
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.nonfull_B_seventh_history

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeFifthBranchHistory t L m d e f g u v ↔
    (NonfullBLargeOneBitHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
      (columnSum e9 J 1=12 → b=1 ∧ j=0)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeOneBitHistory t L m d e f g u v ↔
    (NonfullBLargeZeroBitHighReflectedHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
      (columnSum e9 J 1=12 → b=1)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneLargeZeroBitHighReflectedEarlier t L J b j k d e f a q ↔
    (LowOneLargeTerminalNextEarlier t L J b j k d e f a q) ∧
    (columnSum q J 1=12 → b=0 →
    DecimalDigits.carry (columnSum q J) (J-4)=1 ∧ k=0) := by
  constructor
  · intro h
    exact ⟨h.previous,h.large_zero⟩
  · rintro ⟨previous,large_zero⟩
    exact ⟨previous,large_zero⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeZeroBitHighReflectedHistory t L m d e f g u v ↔
    (NonfullBLargeTerminalNextHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneLargeTerminalNextEarlier t L J b j k d e f a q ↔
    (LowOneLargeTerminalFifthEarlier t L J b j k d e f a q) ∧
    (columnSum q J 1=12 →
    (DecimalDigits.carry (columnSum q J) (J-3)=0 →
      b=1 ∧ j=0 ∧ k=0 ∧ DecimalDigits.carry (columnSum q J) (J-4)=0) ∧
    (b=0 → DecimalDigits.carry (columnSum q J) (J-3)=1 ∧
      (DecimalDigits.carry (columnSum q J) (J-4)=1 → k=0))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.large⟩
  · rintro ⟨previous,large⟩
    exact ⟨previous,large⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeTerminalNextHistory t L m d e f g u v ↔
    (NonfullBLargeTerminalFifthHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeTerminalNextEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneLargeTerminalFifthEarlier t L J b j k d e f a q ↔
    (LowOneLargeEighteenBitEarlier t L J b j k d e f a q) ∧
    (columnSum q J 1=12 →
    ∃ e10 e11 e12 A D,
      LargeEighteenEarlier (t-4) J b
        (DecimalDigits.carry (columnSum q J) (J-3))
        (6+b+b*j+k+9*DecimalDigits.carry (columnSum q J) (J-4))
        A D q e10 e11 e12 ∧
      (A=9 →
        b=1 ∧ DecimalDigits.carry (columnSum q J) (J-3)=1 ∧
        DecimalDigits.carry (columnSum q J) (J-4)=1 ∧ j+k≤1) ∧
      (A=14 →
        b+DecimalDigits.carry (columnSum q J) (J-3)=1 ∧
        ∃ h H, Canonical (orbit 196 ((t-4)-4)) h H ∧ 5≤H ∧ H+1=J ∧
          nextWidth (columnSum h H) H=J ∧
          (∀ i,i<J → nextColumns (columnSum h H) H i=columnSum e12 J i) ∧
          DecimalDigits.carry (columnSum h H) H=1 ∧
          wordPrefix (columnSum h H) 4=
            [10,5,9,DecimalDigits.carry (columnSum q J) (J-3)] ∧
          OverflowTail [6,14,9+DecimalDigits.carry (columnSum q J) (J-3)]
            (segment (columnSum h H) 1 3) 10 1 1 ∧
          wordPrefix (columnSum h H) 5=
            [10,5,9,DecimalDigits.carry (columnSum q J) (J-3),9] ∧
          DecimalDigits.carry (columnSum h H) 4=0 ∧
          DecimalDigits.carry (columnSum h H) 5=0 ∧
          DecimalDigits.carry (columnSum h H) (H-4)=
            DecimalDigits.carry (columnSum h H) (H-5) ∧
          columnSum e12 J 4=9+DecimalDigits.carry (columnSum q J) (J-3)+
            DecimalDigits.carry (columnSum h H) (H-4) ∧
          (DecimalDigits.carry (columnSum q J) (J-3)=0 →
            DecimalDigits.carry (columnSum h H) (H-4)=1))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.large⟩
  · rintro ⟨previous,large⟩
    exact ⟨previous,large⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeTerminalFifthHistory t L m d e f g u v ↔
    (NonfullBLargeEighteenBitHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeTerminalFifthEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneLargeEighteenBitEarlier t L J b j k d e f a q ↔
    (LowOneLargeEighteenEarlier t L J b j k d e f a q) ∧
    (columnSum q J 1=12 →
    ∃ e10 e11 e12 A D,
      LargeEighteenEarlier (t-4) J b
        (DecimalDigits.carry (columnSum q J) (J-3))
        (6+b+b*j+k+9*DecimalDigits.carry (columnSum q J) (J-4))
        A D q e10 e11 e12 ∧
      (A=9 →
        b=1 ∧ DecimalDigits.carry (columnSum q J) (J-3)=1 ∧
        DecimalDigits.carry (columnSum q J) (J-4)=1 ∧ j+k≤1) ∧
      (A=14 → b+DecimalDigits.carry (columnSum q J) (J-3)=1)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.large⟩
  · rintro ⟨previous,large⟩
    exact ⟨previous,large⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLargeEighteenBitHistory t L m d e f g u v ↔
    (NonfullBLowOneLargeEighteenHistory t L m d e f g u v) ∧
    (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeEighteenBitEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · rintro ⟨previous,low_one⟩
    exact ⟨previous,low_one⟩

example (t L C : Nat) (d e f : Nat → Nat) :
    OriginalLargeRows t L C d e f ↔
      (∃ u v, u≤7 ∧ C/2=u ∧ v≤3 ∧
    (Canonical (orbit 196 (t-1)) e L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ i,i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) 4=[5,6,9,u]) ∧
    (Canonical (orbit 196 (t-2)) f L ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ i,i<L → nextColumns (columnSum f L) L i=columnSum e L i) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      wordPrefix (columnSum f L) 4=[2,13,9,v])) := Iff.rfl

example (t L v : Nat) (d e : Nat → Nat) (A D : Nat) :
    OriginalLowNineRows t L v d e A D ↔
      (Canonical (orbit 196 (t-1)) e L ∧
    nextWidth (columnSum e L) L=L ∧
    (∀ i,i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e L) L=0 ∧
    wordPrefix (columnSum e L) 4=[1,6,A,D] ∧ (v=3 → D=11) ∧
    ((A=9 ∧ 10≤D ∧ D≤11) ∨
      (A=14 ∧ ∃ f J C, Canonical (orbit 196 (t-2)) f J ∧
        5≤J ∧ J+1=L ∧ nextWidth (columnSum f J) J=L ∧
        (∀ i,i<L → nextColumns (columnSum f J) J i=columnSum e L i) ∧
        DecimalDigits.carry (columnSum f J) J=1 ∧ C≤2 ∧ D=C+9 ∧
        (v=3 → C=2) ∧ wordPrefix (columnSum f J) 4=[10,5,9,C] ∧
        OverflowTail [6,14,D] (segment (columnSum f J) 1 3) 10 1 1))) := Iff.rfl

example (t L b n C A D : Nat)
    (d e f g : Nat → Nat) :
    LargeEighteenEarlier t L b n C A D d e f g ↔
      ((OriginalLargeRows t L (1+b+9*n) d e f) ∧
       (OriginalLowNineRows (t-2) L (2*n) f g A D) ∧
       (Canonical (orbit 196 t) d L) ∧
       (5≤L) ∧
       (b<2) ∧
       (n<2) ∧
       (wordPrefix (columnSum d L) 5=[10,12,18,1+b+9*n,C]) ∧
       (b=1 ∨ n=1) ∧
       (wordPrefix (columnSum e L) 4=[5,6,9,1+4*n]) ∧
       (wordPrefix (columnSum f L) 4=[2,13,9,2*n]) ∧
       (DecimalDigits.carry (columnSum e L) 3=0 ∧
    DecimalDigits.carry (columnSum e L) (L-3)=0 ∧
    DecimalDigits.carry (columnSum e L) 4=0 ∧
    DecimalDigits.carry (columnSum e L) (L-4)=b*n) ∧
       (DecimalDigits.carry (columnSum f L) 3=1 ∧
    DecimalDigits.carry (columnSum f L) (L-3)=0 ∧
    DecimalDigits.carry (columnSum f L) 4=0 ∧
    DecimalDigits.carry (columnSum f L) (L-4)=0) ∧
       (NoOverflow [10,12,18,1+b+9*n,C]
    (wordPrefix (columnSum e L) 5) 0 0) ∧
       (NoOverflow (wordPrefix (columnSum e L) 5)
    (wordPrefix (columnSum f L) 5) 0 0) ∧
       (columnSum f L 4≤9) ∧
       (b=0 ∨ n=0 → columnSum f L 4≤4) ∧
       (NoOverflow (wordPrefix (columnSum f L) 5)
    (wordPrefix (columnSum g L) 5) 0 0) ∧
       (A=9 →
    D=10+n ∧ b=1 ∧ n=1 ∧ (C=16 ∨ C=17) ∧
    columnSum e L 4=18 ∧ columnSum f L 4=9 ∧ columnSum g L 4=9 ∧
    DecimalDigits.carry (columnSum e L) 5=1 ∧
    DecimalDigits.carry (columnSum f L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) (L-5)=0 ∧
    DecimalDigits.carry (columnSum g L) 4=1 ∧
    DecimalDigits.carry (columnSum g L) (L-4)=0 ∧
    DecimalDigits.carry (columnSum g L) 5=1 ∧
    DecimalDigits.carry (columnSum g L) (L-5)=0) ∧
       (A=14 →
    D=9+n ∧ DecimalDigits.carry (columnSum g L) 4=1 ∧
    DecimalDigits.carry (columnSum g L) (L-4)=1 ∧
    ∃ h J, Canonical (orbit 196 (t-4)) h J ∧ 5≤J ∧ J+1=L ∧
      nextWidth (columnSum h J) J=L ∧
      (∀ i,i<L → nextColumns (columnSum h J) J i=columnSum g L i) ∧
      DecimalDigits.carry (columnSum h J) J=1 ∧
      wordPrefix (columnSum h J) 4=[10,5,9,n] ∧
      OverflowTail [6,14,9+n] (segment (columnSum h J) 1 3) 10 1 1)) := by
  constructor
  · intro h
    exact ⟨h.original_two,h.original_third,h.current,h.width,h.fourth_bit,h.reflected_bit,h.current_prefix,h.nonzero_pair,h.first_prefix,h.second_prefix,h.first_ports,h.second_ports,h.first_trace,h.second_trace,h.fifth_bound,h.small_pair_fifth,h.third_trace,h.third_nine,h.third_fourteen⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneLargeEighteenEarlier t L J b j k d e f a q ↔
      ((LowOneSmallNineEarlier t L J b j k d e f a q) ∧
       (columnSum q J 1=12 →
    ∃ e10 e11 e12 A D,
      LargeEighteenEarlier (t-4) J b
        (DecimalDigits.carry (columnSum q J) (J-3))
        (6+b+b*j+k+9*DecimalDigits.carry (columnSum q J) (J-4))
        A D q e10 e11 e12)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.large⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLowOneLargeEighteenHistory t L m d e f g u v ↔
      ((NonfullBLowOneSmallNineHistory t L m d e f g u v) ∧
       (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneLargeEighteenEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L b C h : Nat)
    (d e f : Nat → Nat) :
    SmallNineEarlier t L b C h d e f ↔
      ((Canonical (orbit 196 t) d L) ∧
       (5≤L) ∧
       (b<2) ∧
       (h<2) ∧
       (wordPrefix (columnSum d L) 5=[10,3,9,1+b,C]) ∧
       (Canonical (orbit 196 (t-1)) e L) ∧
       (nextWidth (columnSum e L) L=L) ∧
       (∀ i,i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
       (DecimalDigits.carry (columnSum e L) L=0) ∧
       (wordPrefix (columnSum e L) 4=[5,1,9+5*h,10+b*(1-h)]) ∧
       (DecimalDigits.carry (columnSum e L) 3=h ∧
    DecimalDigits.carry (columnSum e L) (L-3)=1) ∧
       (DecimalDigits.carry (columnSum e L) 4=1 ∧
    DecimalDigits.carry (columnSum e L) (L-4)=(if h=0 then 1-b else b)) ∧
       (NoOverflow [10,3,9,1+b,C] (wordPrefix (columnSum e L) 5) 0 0) ∧
       (Canonical (orbit 196 (t-2)) f L) ∧
       (nextWidth (columnSum f L) L=L) ∧
       (∀ i,i<L → nextColumns (columnSum f L) L i=columnSum e L i) ∧
       (DecimalDigits.carry (columnSum f L) L=0) ∧
       (wordPrefix (columnSum f L) 4=[2,10,14+2*h,4+b+(10-b)*h]) ∧
       (DecimalDigits.carry (columnSum f L) 3=1 ∧
    DecimalDigits.carry (columnSum f L) (L-3)=h) ∧
       (DecimalDigits.carry (columnSum f L) 4=h ∧
    DecimalDigits.carry (columnSum f L) (L-4)=(if h=0 then 1-b else 1)) ∧
       (NoOverflow (wordPrefix (columnSum e L) 5)
    (wordPrefix (columnSum f L) 5) 0 0) ∧
       (b=0 → h=0 → C≠6 ∧ C≠7)) := by
  constructor
  · intro h
    exact ⟨h.current,h.width,h.fourth_bit,h.neutral_bit,h.current_prefix,h.first,h.first_width,h.first_columns,h.first_mode,h.first_prefix,h.first_third_ports,h.first_fourth_ports,h.first_trace,h.second,h.second_width,h.second_columns,h.second_mode,h.second_prefix,h.second_third_ports,h.second_fourth_ports,h.second_trace,h.excludes_small_fifth⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneSmallNineEarlier t L J b j k d e f a q ↔
      ((LowOneFifthEarlier t L J b j k d e f a q) ∧
       (columnSum q J 1=3 →
    ∃ h e10 e11,
      SmallNineEarlier (t-4) J b
        (6+b+b*j+k+9*DecimalDigits.carry (columnSum q J) (J-4))
        h q e10 e11 ∧
      (b=0 → h=0 → DecimalDigits.carry (columnSum q J) (J-4)=1))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.small⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLowOneSmallNineHistory t L m d e f g u v ↔
      ((NonfullBLowOneFifthHistory t L m d e f g u v) ∧
       (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneSmallNineEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L J b j k : Nat)
    (d e f a q : Nat → Nat) :
    LowOneFifthEarlier t L J b j k d e f a q ↔
      ((NineSeventeenOneEarlier t L J d e f a q) ∧
       (b<2) ∧
       (j<2) ∧
       (k<2) ∧
       (columnSum d L 3=8+9*b) ∧
       (columnSum d L 4=1+5*j+9*k) ∧
       (wordPrefix (columnSum e L) 5=
    [4,18,10,3+5*b,10*(1-b)+(1+5*j+9*k)/2]) ∧
       (wordPrefix (columnSum f L) 5=
    [2,9,5,1+3*b,15*(1-b)+j+2*k]) ∧
       (wordPrefix (columnSum a L) 5=
    [1,4,12,10+b,7+2*b+b*j+k]) ∧
       (DecimalDigits.carry (columnSum e L) 5=1-b ∧
    DecimalDigits.carry (columnSum e L) (L-5)=(1+5*j+9*k)%2) ∧
       (DecimalDigits.carry (columnSum f L) 5=1-b ∧
    DecimalDigits.carry (columnSum f L) (L-5)=
      (10*(1-b)+(1+5*j+9*k)/2)%2) ∧
       (DecimalDigits.carry (columnSum a L) 5=b ∧
    DecimalDigits.carry (columnSum a L) (L-5)=(if b=0 then j else 1-j)) ∧
       (5≤J) ∧
       (columnSum q J 3=
    1+b+9*DecimalDigits.carry (columnSum q J) (J-3)) ∧
       (columnSum q J 4=
    6+b+b*j+k+9*DecimalDigits.carry (columnSum q J) (J-4)) ∧
       (DecimalDigits.carry (columnSum q J) 4=
    DecimalDigits.carry (columnSum q J) (J-3)) ∧
       (DecimalDigits.carry (columnSum q J) 5=
    DecimalDigits.carry (columnSum q J) (J-4)) ∧
       (DecimalDigits.carry (columnSum q J) (J-3)<2) ∧
       (DecimalDigits.carry (columnSum q J) (J-4)<2) ∧
       (DecimalDigits.carry (columnSum q J) (J-5)<2) ∧
       (6+b+b*j+k=9 →
    DecimalDigits.carry (columnSum q J) (J-4)=0 →
    DecimalDigits.carry (columnSum q J) (J-3)=0 ∧
      DecimalDigits.carry (columnSum q J) (J-5)=0) ∧
       (columnSum q J 1=3 →
    DecimalDigits.carry (columnSum q J) (J-3)=0)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.fourth_bit,h.fifth_branch_bit,h.fifth_carry_bit,h.current_fourth,h.current_fifth,h.first_prefix,h.second_prefix,h.third_prefix,h.first_next,h.second_next,h.third_next,h.source_width,h.source_fourth,h.source_fifth,h.source_lower_four,h.source_lower_five,h.source_reflected_three_bit,h.source_reflected_four_bit,h.source_reflected_five_bit,h.source_nine_boundary,h.source_small⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBLowOneFifthHistory t L m d e f g u v ↔
      ((NonfullBSixthHistory t L m d e f g u v) ∧
       (columnSum v (L-2) 2=1 →
    ∃ b j e6 e7 e8 e9 J,
      LowOneFifthEarlier (t-5) (L-2) J b j
        (DecimalDigits.carry (columnSum v (L-2)) (L-2-4))
        v e6 e7 e8 e9)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.low_one⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBSixthHistory t L m d e f g u v ↔
      ((NonfullBHighThirdGrowingHistory t L m d e f g u v) ∧
       (columnSum f L 4=9) ∧
       (DecimalDigits.carry (columnSum g L) 4=1) ∧
       (DecimalDigits.carry (columnSum u (L-1)) 4=0) ∧
       (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)≤1) ∧
       (DecimalDigits.carry (columnSum v (L-2)) 5=
      DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) ∧
       ((columnSum g L 4=4 ∧ columnSum u (L-1) 4=14 ∧
      DecimalDigits.carry (columnSum g L) (L-5)=0 ∧
      columnSum v (L-2) 4=6+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) ∨
    (columnSum g L 4=9 ∧ columnSum u (L-1) 4=9 ∧
      DecimalDigits.carry (columnSum g L) (L-5)=0 ∧
      DecimalDigits.carry (columnSum u (L-1)) (L-1-5)=1 ∧
      columnSum v (L-2) 4=1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.second_fifth,h.third_lower_four,h.fourth_lower_four,h.fifth_bit,h.fifth_lower_five,h.cases⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBHighThirdGrowingHistory t L m d e f g u v ↔
      ((NonfullBFifthHistory t L m d e f g u v) ∧
       (columnSum v (L-2) 2=10 →
    ∃ e6 K p z w n, GrowingHistory (t-5) (L-2) K p z w n v e6)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.high_incoming⟩
  · intro h
    exact ⟨h.1,h.2⟩

example (t L J : Nat)
    (d e f a b : Nat → Nat) :
    NineSeventeenOneEarlier t L J d e f a b ↔
      ((Canonical (orbit 196 t) d L) ∧
       (wordPrefix (columnSum d L) 3 = [9,17,1]) ∧
       (Canonical (orbit 196 (t - 1)) e L) ∧
       (DecimalDigits.carry (columnSum e L) L = 0) ∧
       (nextWidth (columnSum e L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum e L) L i = columnSum d L i) ∧
       (wordPrefix (columnSum e L) 3 = [4,18,10]) ∧
       (SevenColumn.NoOverflow [9,17,1]
    (wordPrefix (columnSum e L) 3) 0 0) ∧
       (Canonical (orbit 196 (t - 2)) f L) ∧
       (DecimalDigits.carry (columnSum f L) L = 0) ∧
       (nextWidth (columnSum f L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum f L) L i = columnSum e L i) ∧
       (wordPrefix (columnSum f L) 3 = [2,9,5]) ∧
       (DecimalDigits.carry (columnSum f L) 1 = 0 ∧
    DecimalDigits.carry (columnSum f L) 2 = 0 ∧
    DecimalDigits.carry (columnSum f L) 3 = 0) ∧
       (DecimalDigits.carry (columnSum f L) (L - 1) = 0 ∧
    DecimalDigits.carry (columnSum f L) (L - 2) = 0 ∧
    DecimalDigits.carry (columnSum f L) (L - 3) = 0) ∧
       (Canonical (orbit 196 (t - 3)) a L) ∧
       (DecimalDigits.carry (columnSum a L) L = 0) ∧
       (nextWidth (columnSum a L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum a L) L i = columnSum f L i) ∧
       (wordPrefix (columnSum a L) 3 = [1,4,12]) ∧
       (DecimalDigits.carry (columnSum a L) 1 = 0 ∧
    DecimalDigits.carry (columnSum a L) 2 = 0 ∧
    DecimalDigits.carry (columnSum a L) 3 = 1) ∧
       (DecimalDigits.carry (columnSum a L) (L - 1) = 0 ∧
    DecimalDigits.carry (columnSum a L) (L - 2) = 1 ∧
    DecimalDigits.carry (columnSum a L) (L - 3) = 1) ∧
       (OneFourEarlier (t - 3) L 0 J a b)) := by
  constructor
  · intro h
    exact ⟨h.current,h.current_prefix,h.first,h.first_mode,h.first_width,h.first_columns,h.first_prefix,h.first_trace,h.second,h.second_mode,h.second_width,h.second_columns,h.second_prefix,h.second_lower,h.second_reverse,h.third,h.third_mode,h.third_width,h.third_columns,h.third_prefix,h.third_lower,h.third_reverse,h.fourth⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBActualHistory t L m d e f g u v ↔
      ((Direct196Nongrowth.EntryFrontier.NonfullB t L d) ∧
       (110 ≤ t) ∧
       (Canonical (orbit 196 t) d L) ∧
       (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
       (Palindrome (orbit 196 (t + 1))) ∧
       (DecimalDigits.carry (columnSum d L) L = 1) ∧
       (4 ≤ m) ∧
       (m + 4 ≤ L) ∧
       (2 * m + 9 ≤ L) ∧
       (wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11) ∧
       (Canonical (orbit 196 (t - 1)) e L) ∧
       (DecimalDigits.carry (columnSum e L) L = 0) ∧
       (wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m) ∧
       (nextWidth (columnSum e L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum e L) L i = columnSum d L i) ∧
       (Canonical (orbit 196 (t - 2)) f L) ∧
       (DecimalDigits.carry (columnSum f L) L = 0) ∧
       (∃ w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11,
    wordPrefix (columnSum f L) (m + 4) = 2 :: 17 :: w) ∧
       (nextWidth (columnSum f L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum f L) L i = columnSum e L i) ∧
       (Canonical (orbit 196 (t - 3)) g L) ∧
       (DecimalDigits.carry (columnSum g L) L = 0) ∧
       (wordPrefix (columnSum g L) 3 = [1,8,17]) ∧
       (nextWidth (columnSum g L) L = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum g L) L i = columnSum f L i) ∧
       (Canonical (orbit 196 (t - 4)) u (L - 1)) ∧
       (DecimalDigits.carry (columnSum u (L - 1)) (L - 1) = 1) ∧
       (wordPrefix (columnSum u (L - 1)) 3 = [10,7,9]) ∧
       (DecimalDigits.carry (columnSum u (L - 1)) 3 = 0) ∧
       (DecimalDigits.carry (columnSum u (L - 1)) (L - 1 - 3) = 1) ∧
       (extended (columnSum u (L - 1)) (L - 1) (L - 1 - 3) = 0) ∧
       (nextWidth (columnSum u (L - 1)) (L - 1) = L) ∧
       (∀ i, i < L →
    nextColumns (columnSum u (L - 1)) (L - 1) i = columnSum g L i) ∧
       (columnSum u (L - 1) 3 ≤ 11) ∧
       (Canonical (orbit 196 (t - 5)) v (L - 2)) ∧
       (DecimalDigits.carry (columnSum v (L - 2)) (L - 2) = 1) ∧
       (wordPrefix (columnSum v (L - 2)) 3 = [9,17,1] ∨
    wordPrefix (columnSum v (L - 2)) 3 = [9,17,10]) ∧
       (nextWidth (columnSum v (L - 2)) (L - 2) = L - 1) ∧
       (∀ i, i < L - 1 →
    nextColumns (columnSum v (L - 2)) (L - 2) i = columnSum u (L - 1) i)) := by
  constructor
  · intro h
    exact ⟨h.original,h.late,h.current,h.no_earlier_palindrome,h.next_palindrome,h.current_mode,h.gap,h.fit,h.width_bound,h.current_prefix,h.first,h.first_mode,h.first_prefix,h.first_width,h.first_columns,h.second,h.second_mode,h.second_language,h.second_width,h.second_columns,h.third,h.third_mode,h.third_prefix,h.third_width,h.third_columns,h.fourth,h.fourth_mode,h.fourth_prefix,h.fourth_lower,h.fourth_reverse,h.fourth_delay,h.fourth_width,h.fourth_columns,h.fourth_bound,h.fifth,h.fifth_mode,h.fifth_prefix,h.fifth_width,h.fifth_columns⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

example (t L m : Nat) (d e f g u v : Nat → Nat) :
    NonfullBOneRefined t L m d e f g u v ↔
      (NonfullBActualHistory t L m d e f g u v ∧
    (columnSum v (L - 2) 2 = 1 →
      ∃ e6 e7 e8 e9 J,
        NineSeventeenOneEarlier (t - 5) (L - 2) J v e6 e7 e8 e9)) := Iff.rfl

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBFourthHistory t L m d e f g u v ↔
      ((NonfullBOneRefined t L m d e f g u v) ∧
       (columnSum f L 3 = 4 ∨ columnSum f L 3 = 9) ∧
       (DecimalDigits.carry (columnSum g L) 3 = 1) ∧
       (DecimalDigits.carry (columnSum g L) (L - 3) = 0) ∧
       ((columnSum f L 3 = 4 ∧ columnSum g L 3 = 1 ∧
      columnSum u (L - 1) 3 = 11 ∧
      DecimalDigits.carry (columnSum g L) (L - 4) = 1 ∧
      columnSum v (L - 2) 2 = 1 ∧ columnSum v (L - 2) 3 = 9 ∧
      DecimalDigits.carry (columnSum v (L - 2)) (L - 2 - 3) = 1 ∧
      DecimalDigits.carry (columnSum v (L - 2)) (L - 2 - 4) = 1) ∨
    (columnSum f L 3 = 9 ∧ columnSum g L 3 = 9 ∧
      columnSum u (L - 1) 3 = 9 ∧
      DecimalDigits.carry (columnSum g L) (L - 4) = 0 ∧
      DecimalDigits.carry (columnSum u (L - 1)) (L - 1 - 4) = 1 ∧
      ((columnSum v (L - 2) 3 = 8 ∧
          DecimalDigits.carry (columnSum v (L - 2)) (L - 2 - 3) = 0) ∨
        (columnSum v (L - 2) 3 = 17 ∧
          DecimalDigits.carry (columnSum v (L - 2)) (L - 2 - 3) = 1))))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.second_fourth,h.third_lower,h.third_reverse,h.cases⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBHighFourthHistory t L m d e f g u v ↔
      ((NonfullBFourthHistory t L m d e f g u v) ∧
       (columnSum v (L-2) 2=10 → columnSum v (L-2) 3=8) ∧
       (wordPrefix (columnSum v (L-2)) 4=[9,17,1,8] ∨
    wordPrefix (columnSum v (L-2)) 4=[9,17,1,9] ∨
    wordPrefix (columnSum v (L-2)) 4=[9,17,1,17] ∨
    wordPrefix (columnSum v (L-2)) 4=[9,17,10,8])) := by
  constructor
  · intro h
    exact ⟨h.previous,h.high_third,h.earliest_cases⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2⟩

example (t L m : Nat)
    (d e f g u v : Nat → Nat) :
    NonfullBFifthHistory t L m d e f g u v ↔
      ((NonfullBHighFourthHistory t L m d e f g u v) ∧
       (columnSum f L 3=9) ∧
       (wordPrefix (columnSum v (L-2)) 4=[9,17,1,8] ∨
    wordPrefix (columnSum v (L-2)) 4=[9,17,1,17] ∨
    wordPrefix (columnSum v (L-2)) 4=[9,17,10,8])) := by
  constructor
  · intro h
    exact ⟨h.previous,h.second_fourth,h.earliest_cases⟩
  · intro h
    exact ⟨h.1,h.2.1,h.2.2⟩

private theorem original_canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact @NormalizationBridge.canonical_admissible n d L hc

#check original_canonical_admissible
#print axioms original_canonical_admissible

private theorem original_carry_bounded (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact @DecimalDigits.carry_bounded q L hq

#check original_carry_bounded
#print axioms original_carry_bounded

private theorem original_folded_carry_transition (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact @FoldedDecimal.folded_carry_transition q L i hi hs

#check original_folded_carry_transition
#print axioms original_folded_carry_transition

private theorem original_folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by
  exact @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#check original_folded_emission_no_overflow
#print axioms original_folded_emission_no_overflow

private theorem original_ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  exact nonfullLargeOneCell[ng_cell] p L i lo hi y ha hfit hng hl hh hy

#check original_ng_cell
#print axioms original_ng_cell

private theorem original_growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact nonfullLargeOneGrowing[growing_row] K W S P admissible width growing mapped i positive room

#check original_growing_row
#print axioms original_growing_row

private theorem original_prefix_value (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hp : wordPrefix q k = w) (i : Nat) (hi : i < k) :
    q i = w.getD i 0 := by
  exact @Direct196Overflow.ZeroGapBWhole.prefix_value q k w hp i hi

#check original_prefix_value
#print axioms original_prefix_value

private theorem original_growing_output_bounds (A p v a z : Nat)
    (hp : p < 2) (hz : z < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : v = lowDigit a p + lowDigit (A+9*p) z) :
    A ≤ v+1 ∧ v ≤ A+10 := by
  exact @Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds A p v a z hp hz hy hv

#check original_growing_output_bounds
#print axioms original_growing_output_bounds

private theorem original_grammar_after_two_nines
    (m : Nat) (w : List Nat) (room : 4≤m)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (firstNine : w.getD 1 0=9) (secondNine : w.getD 2 0=9) :
    w.getD 3 0=4 ∨ w.getD 3 0=9 := by
  exact nonfullLargeFifthPrior[grammar_after_two_nines] m w room member firstNine secondNine

#check original_grammar_after_two_nines
#print axioms original_grammar_after_two_nines

private theorem original_ng_old_inverse
    (x lo hi y a b : Nat) (h : NgCell x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi := by
  exact nonfullLargeOneCell[ng_old_inverse] x lo hi y a b h positive bound notNine lobit

#check original_ng_old_inverse
#print axioms original_ng_old_inverse

private theorem original_growing_source_balance (A B p a z r : Nat)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+B = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : carry a r = z) :
    a = B+9*z ∧ carry a p = z := by
  exact @Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance A B p a z r hB hB8 hp ha hz hr hy hv hreverse

#check original_growing_source_balance
#print axioms original_growing_source_balance

private theorem original_fifth_nine_join
    (G U gNext uNext : Nat)
    (gNextBit : gNext≤1) (uNextBit : uNext≤1)
    (_gBound : G≤18) (uBound : U≤18)
    (gReverse : 0=(G+gNext)/10)
    (gEmission : 9=(G+1)%10+(G+gNext)%10)
    (uReverse : 1=(U+uNext)/10)
    (uEmission : G=U%10) :
    (G=4 ∧ U=14 ∧ gNext=0) ∨
      (G=9 ∧ U=9 ∧ gNext=0 ∧ uNext=1) := by
  exact nonfullSeventhPrior[fifth_nine_join] G U gNext uNext gNextBit uNextBit _gBound uBound gReverse gEmission uReverse uEmission

#check original_fifth_nine_join
#print axioms original_fifth_nine_join

private theorem original_nonfull_B_large_fifth_branch_history
    (t L : Nat) (d : Nat → Nat)
    (late : 110≤t)
    (can : Canonical (orbit 196 t) d L)
    (noEarlier : ∀ s,s≤t → ¬ Palindrome (orbit 196 s))
    (nextPalindrome : Palindrome (orbit 196 (t+1)))
    (grow : DecimalDigits.carry (columnSum d L) L=1)
    (nonfull : Direct196Nongrowth.EntryFrontier.NonfullB t L d) :
    ∃ m e f g u v, NonfullBLargeFifthBranchHistory t L m d e f g u v := by
  exact @P196.Actual196NongrowthAdjacency.NonfullBLargeFifthBranchRestriction.nonfull_B_large_fifth_branch_history t L d late can noEarlier nextPalindrome grow nonfull

#check original_nonfull_B_large_fifth_branch_history
#print axioms original_nonfull_B_large_fifth_branch_history

end P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.Audit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit

macro "auditHighFifthOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_prefix_six (q : Nat → Nat) :
    wordPrefix q 6=[q 0,q 1,q 2,q 3,q 4,q 5] := by
  exact auditHighFifthOwn[prefix_six] q

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_prefix_six
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_prefix_six

private theorem literal_high_sixth_terminal_values
    (Q E F G el er fl fr gl gr : Nat)
    (choices : Q=7 ∨ Q=8 ∨ Q=16 ∨ Q=17)
    (first : highFifthOriginalCell[NgCell] E 1 1 Q el er)
    (second : highFifthOriginalCell[NgCell] F 0 0 E fl fr)
    (third : highFifthOriginalCell[NgCell] G 1 0 F gl gr) :
    ((G=2 ∨ G=3) ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=1) ∨
    (G=4 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ gl=0 ∧ gr=0) ∨
    (G=9 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ gl=1 ∧ gr=0) := by
  exact auditHighFifthOwn[high_sixth_terminal_values] Q E F G el er fl fr gl gr choices first second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_high_sixth_terminal_values
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_high_sixth_terminal_values

private theorem literal_low_terminal_next_bound
    (E F G lo a b c d : Nat) (lowBit : lo<2) (upper : E≤9)
    (second : highFifthOriginalCell[NgCell] F 0 0 E a b)
    (third : highFifthOriginalCell[NgCell] G lo 0 F c d) :
    G≤2 ∧ (lo=1 → G≤1) := by
  exact auditHighFifthOwn[low_terminal_next_bound] E F G lo a b c d lowBit upper second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_low_terminal_next_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_low_terminal_next_bound

private theorem literal_high_terminal_next_gap
    (F G a b : Nat) (lower : 9≤F)
    (cell : highFifthOriginalCell[NgCell] G 0 1 F a b) :
    9≤G ∧ (G=9 ∨ 14≤G) := by
  exact auditHighFifthOwn[high_terminal_next_gap] F G a b lower cell

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_high_terminal_next_gap
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_high_terminal_next_gap

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.supplied_nonfull_B_high_fifth_terminal_sixth t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.supplied_nonfull_B_high_fifth_terminal_sixth
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.supplied_nonfull_B_high_fifth_terminal_sixth

example (x lo hi y a b : Nat) :
    highFifthOriginalCell[NgCell] x lo hi y a b ↔
      x≤18 ∧ a≤1 ∧ b≤1 ∧
      a=(x+lo)/10 ∧ hi=(x+b)/10 ∧
      y+10*(a+hi)=2*x+lo+b := Iff.rfl

private theorem literal_original_ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    highFifthOriginalCell[NgCell] (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  exact highFifthOriginalCell[ng_cell] p L i lo hi y ha hfit hng hl hh hy

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_ng_cell
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_ng_cell

private theorem literal_original_carry_bounded (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_carry_bounded
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_carry_bounded

private theorem literal_original_folded_carry_transition (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_folded_carry_transition
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_folded_carry_transition

private theorem literal_original_canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact NormalizationBridge.canonical_admissible n d L hc

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_canonical_admissible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit.literal_original_canonical_admissible

example (q : Nat → Nat) (L : Nat) (hq : ∀ i, i<L → q i≤18)
    (i : Nat) (room : i≤L) : DecimalDigits.carry q i≤1 :=
  DecimalDigits.carry_bounded q L hq i room

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth.Audit


/-! Complete imported applications; no copied candidate proof. -/
set_option autoImplicit false
set_option Elab.async false

namespace FreshFourteenNineColumnActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization LychrelCertificates DecimalQuantitativeMass
open SevenColumnProjection SevenColumn SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry

example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors

example
    (t L a b c d e : Nat) (digits : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible t L a b c d e digits late canonical ha hb hc hd he word

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible


example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors

macro "nineAncestryOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem literal_long_iteration_path
    (k : Nat) (q : Nat → Nat) (L : Nat) (positive : 0<k)
    (admissible : Admissible L q) (room : k≤L) (n : Nat) :
    k≤(iterPairs q L n).1 ∧
    BackPath (LongEdge k) n
      (wordPrefix (iterPairs q L n).2 k) (wordPrefix q k) :=
  nineAncestryOwn[long_iteration_path] k q L positive admissible room n

#check literal_long_iteration_path
#print axioms literal_long_iteration_path

theorem literal_canonical_recent_prefix_path
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  nineAncestryOwn[canonical_recent_prefix_path] t L k n d positive past wide canonical

#check literal_canonical_recent_prefix_path
#print axioms literal_canonical_recent_prefix_path

example (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) :=
  @OverflowCarryNormalization.iterPairs_representation n d q L k hcan hrep

#check OverflowCarryNormalization.iterPairs_representation
#print axioms OverflowCarryNormalization.iterPairs_representation

example (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :
    Admissible (iterPairs q L k).1 (iterPairs q L k).2 :=
  @CarryHistory.iterPairs_admissible q L k ha

#check CarryHistory.iterPairs_admissible
#print axioms CarryHistory.iterPairs_admissible

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  @NormalizationBridge.canonical_admissible n d L hc

#check NormalizationBridge.canonical_admissible
#print axioms NormalizationBridge.canonical_admissible

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  @DecimalWidthGrowth.numeric196_width_bounds K

#check DecimalWidthGrowth.numeric196_width_bounds
#print axioms DecimalWidthGrowth.numeric196_width_bounds

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : decimalLength n = L :=
  @DecimalQuantitativeMass.decimalLength_of_canonical n d L hc

#check DecimalQuantitativeMass.decimalLength_of_canonical
#print axioms DecimalQuantitativeMass.decimalLength_of_canonical

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i, i < L → a i ≤ 9) (hb : ∀ i, i < L → b i ≤ 9)
    (heq : value a L = value b L) : ∀ i, i < L → a i = b i :=
  @DecimalDigits.value_injective a b L ha hb heq

#check DecimalDigits.value_injective
#print axioms DecimalDigits.value_injective

example (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b :=
  @LychrelCertificates.orbit_add n a b

#check LychrelCertificates.orbit_add
#print axioms LychrelCertificates.orbit_add

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) :=
  @SevenColumnProjection.actual_longCompatible q L k ha hk0 hk

#check SevenColumnProjection.actual_longCompatible
#print axioms SevenColumnProjection.actual_longCompatible

example (q : Nat → Nat) (k : Nat) :
    (wordPrefix q k).length = k :=
  @SevenColumnProjection.prefix_length q k

#check SevenColumnProjection.prefix_length
#print axioms SevenColumnProjection.prefix_length

example (q : Nat → Nat) (L : Nat) : L ≤ nextWidth q L :=
  @Agent124.PrefixK.width_le_nextWidth q L

#check Agent124.PrefixK.width_le_nextWidth
#print axioms Agent124.PrefixK.width_le_nextWidth

example (k : Nat) (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) : projectK k q L = projectK k r L :=
  @Agent124.PrefixK.projectK_congr k q r L h

#check Agent124.PrefixK.projectK_congr
#print axioms Agent124.PrefixK.projectK_congr

example (k : Nat) (q : Nat → Nat) (L : Nat) (hL : k ≤ L) :
    projectK k q L = wordPrefix q k :=
  @Agent124.PrefixK.projectK_long k q L hL

#check Agent124.PrefixK.projectK_long
#print axioms Agent124.PrefixK.projectK_long

example
    (n a b c d e : Nat) (q : List Nat)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound n a b c d e q ha hb hc hd he path

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound

example (R : Word → Word → Prop) (p : Word) : BackPath R 0 p p :=
  @BackPath.refl R p

example (R : Word → Word → Prop) (p q z : Word) (n : Nat)
    (edge : R p q) (tail : BackPath R n q z) : BackPath R (n+1) p z :=
  @BackPath.step R p q z n edge tail

example (width : Nat) (p q : Word) :
    LongEdge width p q ↔ p.length=width ∧ SevenColumn.LongCompatible p q := Iff.rfl


example (n : Nat) (d : Nat → Nat) (L : Nat) :
    Canonical n d L ↔ (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

example (q : Nat → Nat) (L : Nat) : iterPairs q L 0=(L,q) := rfl

example (q : Nat → Nat) (L n : Nat) :
    iterPairs q L (n+1)=
      (nextWidth (iterPairs q L n).2 (iterPairs q L n).1,
       nextColumns (iterPairs q L n).2 (iterPairs q L n).1) := rfl

example (k : Nat) (q : Nat → Nat) (L : Nat) :
    projectK k q L=wordPrefix q (min L k) := rfl

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i,i<L → a i≤9) (hb : ∀ i,i<L → b i≤9)
    (heq : value a L=value b L) (i : Nat) (room : i<L) : a i=b i :=
  @DecimalDigits.value_injective a b L ha hb heq i room

example
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors t L k n d positive past wide canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors

end FreshFourteenNineColumnActualAncestryAudit


open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example
    (n a : Nat) (q : List Nat)
    (range : 11≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,2,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound n a q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound

example
    (n a : Nat) (q : List Nat)
    (range : 12≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,3,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound n a q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound

example
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,4,0] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound n q path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound

example
    (n a : Nat) (q : List Nat)
    (small : a≤5)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,9,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound n a q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
set_option autoImplicit false
set_option Elab.async false

macro "auditHighRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_prefix_seven (q : Nat → Nat) :
    wordPrefix q 7=[q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  exact auditHighRankOwn[prefix_seven] q

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.FullAudit.literal_prefix_seven
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.FullAudit.literal_prefix_seven

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.supplied_nonfull_B_high_fifth_terminal_rank_refinement t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.supplied_nonfull_B_high_fifth_terminal_rank_refinement
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.supplied_nonfull_B_high_fifth_terminal_rank_refinement

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
set_option autoImplicit false
set_option Elab.async false

macro "auditHighWindowOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_upstream_k_one_cells
    (V E F A el er fl fr al ar : Nat)
    (first : highWindowOriginal[NgCell] E 0 0 V el er)
    (second : highWindowOriginal[NgCell] F 0 1 E fl fr)
    (third : highWindowOriginal[NgCell] A 1 1 F al ar)
    (choices : V=8 ∨ V=17) :
    el=0 ∧ fl=1 ∧ fr=0 ∧ al=1 ∧ ar=1 ∧
    ((V=8 ∧ E=4 ∧ F=12 ∧ A=15 ∧ er=0) ∨
      (V=17 ∧ E=8 ∧ F=14 ∧ A=16 ∧ er=1)) := by
  exact auditHighWindowOwn[upstream_k_one_cells] V E F A el er fl fr al ar first second third choices

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_upstream_k_one_cells
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_upstream_k_one_cells

private theorem literal_third_window
    (A F a b : Nat) (upper : F≤9)
    (cell : highWindowOriginal[NgCell] A 1 1 F a b) :
    9≤A ∧ A≤14 := by
  exact auditHighWindowOwn[third_window] A F a b upper cell

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_third_window
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_third_window

private theorem literal_third_lower_window
    (E F A a b c d : Nat) (lower : 9≤E)
    (second : highWindowOriginal[NgCell] F 1 0 E a b)
    (third : highWindowOriginal[NgCell] A 1 1 F c d) :
    11≤A := by
  exact auditHighWindowOwn[third_lower_window] E F A a b c d lower second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_third_lower_window
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit.literal_third_lower_window

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 6=0 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 6=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-6)=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 6=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-6)=1 ∧
    9≤columnSum e8 (L-2) 6 ∧ columnSum e8 (L-2) 6≤14 ∧
    ((columnSum v (L-2) 5=8 ∧ columnSum e6 (L-2) 5=4 ∧
        columnSum e7 (L-2) 5=12 ∧ columnSum e8 (L-2) 5=15 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-6)=0) ∨
      (columnSum v (L-2) 5=17 ∧ columnSum e6 (L-2) 5=8 ∧
        columnSum e7 (L-2) 5=14 ∧ columnSum e8 (L-2) 5=16 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-6)=1)) ∧
    (columnSum v (L-2) 5=17 → 11≤columnSum e8 (L-2) 6) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.supplied_nonfull_B_k_one_source_sixth_window t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.supplied_nonfull_B_k_one_source_sixth_window
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.supplied_nonfull_B_k_one_source_sixth_window

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
set_option autoImplicit false
set_option Elab.async false

macro "auditHighSourceOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_prefix_seven (q : Nat → Nat) :
    wordPrefix q 7=[q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  exact auditHighSourceOwn[prefix_seven] q

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit.literal_prefix_seven
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit.literal_prefix_seven

private theorem literal_coupled_sixth_window
    (Q q E F G e f g el er fl fr gl gr ea eb fa fb ga gb w wn A : Nat)
    (choices : Q=7 ∨ Q=8 ∨ Q=16 ∨ Q=17)
    (first5 : highSourceOriginal[NgCell] E 1 1 Q el er)
    (second5 : highSourceOriginal[NgCell] F 0 0 E fl fr)
    (third5 : highSourceOriginal[NgCell] G 1 0 F gl gr)
    (first6 : highSourceOriginal[NgCell] e el er q ea eb)
    (second6 : highSourceOriginal[NgCell] f fl fr e fa fb)
    (third6 : highSourceOriginal[NgCell] g gl gr f ga gb)
    (remaining : ((G=2 ∨ G=3) ∧ g=9) ∨ (G=4 ∧ (g=1 ∨ g=2)))
    (wBit : w≤1) (wnBit : wn≤1) (reverse : w=(q+wn)/10)
    (grow : A=(q+(Q+1)/10)%10+(Q+w)%10)
    (lower : 9≤A) (upper : A≤14) :
    Q=17 ∧ G=4 ∧ g=1 ∧ 10≤q ∧ q≤15 := by
  exact auditHighSourceOwn[coupled_sixth_window] Q q E F G e f g el er fl fr gl gr ea eb fa fb ga gb w wn A choices first5 second5 third5 first6 second6 third6 remaining wBit wnBit reverse grow lower upper

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit.literal_coupled_sixth_window
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit.literal_coupled_sixth_window

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.supplied_nonfull_B_high_fifth_source_sixth_restriction t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.supplied_nonfull_B_high_fifth_source_sixth_restriction
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.supplied_nonfull_B_high_fifth_source_sixth_restriction

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.FullAudit

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example
    (n b : Nat) (q : List Nat)
    (small : b≤7)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,2,9,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (small : b≤6)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,3,9,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (small : b≤8)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,1,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (range : 11≤b ∧ b≤18)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,2,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound n b q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion
set_option autoImplicit false
set_option Elab.async false

macro "auditTwelveOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_prefix_eight (q : Nat → Nat) :
    wordPrefix q 8=[q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] := by
  exact auditTwelveOwn[prefix_eight] q

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_prefix_eight
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_prefix_eight

private theorem literal_terminal_twelve_sixth
    (E F el er fl fr gl gr : Nat)
    (first : twelveOriginal[NgCell] E 1 0 12 el er)
    (second : twelveOriginal[NgCell] F 0 0 E fl fr)
    (third : twelveOriginal[NgCell] 1 0 0 F gl gr) :
    E=5 ∧ F=2 ∧ el=0 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=0 := by
  exact auditTwelveOwn[terminal_twelve_sixth] E F el er fl fr gl gr first second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_terminal_twelve_sixth
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_terminal_twelve_sixth

private theorem literal_terminal_nine_seventh
    (Q E F el er fl fr gl gr : Nat)
    (first : twelveOriginal[NgCell] E 0 1 Q el er)
    (second : twelveOriginal[NgCell] F 0 1 E fl fr)
    (third : twelveOriginal[NgCell] 9 0 0 F gl gr) :
    12≤Q ∧ Q≤15 := by
  exact auditTwelveOwn[terminal_nine_seventh] Q E F el er fl fr gl gr first second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_terminal_nine_seventh
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_terminal_nine_seventh

private theorem literal_upstream_twelve_sixth
    (V E F el er fl fr al ar : Nat)
    (first : twelveOriginal[NgCell] E 0 1 V el er)
    (second : twelveOriginal[NgCell] F 1 0 E fl fr)
    (third : twelveOriginal[NgCell] 11 1 1 F al ar) :
    F=4 ∧ fl=0 ∧ al=1 ∧ ar=1 ∧ E=9+fr ∧
      (fr=0 → E=9 ∧ er=1) := by
  exact auditTwelveOwn[upstream_twelve_sixth] V E F el er fl fr al ar first second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_upstream_twelve_sixth
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit.literal_upstream_twelve_sixth

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (twelve : columnSum e9 J 6=12) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.supplied_nonfull_B_high_fifth_source_twelve_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne twelve

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.supplied_nonfull_B_high_fifth_source_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.supplied_nonfull_B_high_fifth_source_twelve_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion.FullAudit

namespace NonfullBHighFifthFifteenImpossibleAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible

set_option autoImplicit false
set_option Elab.async false

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qFifteen : columnSum e9 J 6=15) : False := by
  exact supplied_nonfull_B_high_fifth_fifteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne qSeventeen qFifteen

#check supplied_nonfull_B_high_fifth_fifteen_impossible
#print axioms supplied_nonfull_B_high_fifth_fifteen_impossible
end NonfullBHighFifthFifteenImpossibleAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction.Audit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible

set_option autoImplicit false
set_option Elab.async false
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction.supplied_nonfull_B_high_fifth_thirteen_fourteen_restriction t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction.supplied_nonfull_B_high_fifth_thirteen_fourteen_restriction
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction.supplied_nonfull_B_high_fifth_thirteen_fourteen_restriction

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction.Audit


namespace P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
set_option autoImplicit false
set_option Elab.async false

macro "auditSeventhNineOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_grammar_after_three_nines_tail
    (m : Nat) (w : List Nat) (room : 4≤m)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (firstNine : w.getD 1 0=9) (secondNine : w.getD 2 0=9)
    (thirdNine : w.getD 3 0=9) :
    ∃ n z, m=n+4 ∧ z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      w=14::9::9::9::z := by
  exact auditSeventhNineOwn[grammar_after_three_nines_tail] m w room member firstNine secondNine thirdNine

#check P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit.literal_grammar_after_three_nines_tail
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit.literal_grammar_after_three_nines_tail

private theorem literal_grammar_ten_state_following
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10) :
    (z.getD 0 0=4 ∧ (z.getD 1 0=4 ∨ z.getD 1 0=7)) ∨
      (z.getD 0 0=7 ∧ z.getD 1 0=2) ∨ z.getD 0 0=9 := by
  exact auditSeventhNineOwn[grammar_ten_state_following] n z member

#check P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit.literal_grammar_ten_state_following
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit.literal_grammar_ten_state_following

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    columnSum f L 6=9 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.supplied_nonfull_B_low_fifth_seventh_nine t L m d e f g u v sixth lowFifth

#check P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.supplied_nonfull_B_low_fifth_seventh_nine
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.supplied_nonfull_B_low_fifth_seventh_nine

end P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine.FullAudit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory
set_option autoImplicit false
set_option Elab.async false

macro "auditCorrelatedOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_selected_sixth_cells
    (Q V E F A U G el er fl fr al ar vh vn uh gl gr : Nat)
    (choices : Q=13 ∨ Q=14)
    (aGrow : A=(Q+1)%10+8)
    (first : correlatedOriginal[NgCell] E 0 1 V el er)
    (second : correlatedOriginal[NgCell] F 1 0 E fl fr)
    (third : correlatedOriginal[NgCell] A 1 1 F al ar)
    (outer : correlatedOriginal[NgCell] G 1 0 9 gl gr)
    (vBound : V≤18) (uBound : U≤18)
    (vhBit : vh≤1) (vnBit : vn≤1) (uhBit : uh≤1)
    (vReverse : vh=(V+vn)/10) (uReverse : 1=(U+uh)/10)
    (vGrow : U=(V+1)%10+(17+vh)%10)
    (uGrow : G=U%10) :
    el=1 ∧ fl=0 ∧ al=1 ∧ fr=0 ∧ gr=0 ∧
    ((Q=13 ∧ V=6 ∧ E=13 ∧ F=6 ∧ A=12 ∧ U=14 ∧ G=4 ∧
        er=0 ∧ ar=1 ∧ gl=0) ∨
      (Q=14 ∧ V=10 ∧ E=15 ∧ F=7 ∧ A=13 ∧ U=9 ∧ G=9 ∧
        er=0 ∧ ar=0 ∧ gl=1 ∧ uh=1) ∨
      (Q=14 ∧ V=15 ∧ E=17 ∧ F=8 ∧ A=13 ∧ U=14 ∧ G=4 ∧
        er=1 ∧ ar=1 ∧ gl=0)) := by
  exact auditCorrelatedOwn[selected_sixth_cells] Q V E F A U G el er fl fr al ar vh vn uh gl gr choices aGrow first second third outer vBound uBound vhBit vnBit uhBit vReverse uReverse vGrow uGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.FullAudit.literal_selected_sixth_cells
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.FullAudit.literal_selected_sixth_cells

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.supplied_nonfull_B_high_fifth_correlated_sixth_history t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.supplied_nonfull_B_high_fifth_correlated_sixth_history
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.supplied_nonfull_B_high_fifth_correlated_sixth_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine

set_option autoImplicit false
set_option Elab.async false

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.Audit

macro "directTwelveOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem imported_grammar_after_nine_bounds
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    4≤z.getD 1 0 ∧ z.getD 1 0≤9 := by
  exact directTwelveOwn[grammar_after_nine_bounds] n z member nine

#check imported_grammar_after_nine_bounds
#print axioms imported_grammar_after_nine_bounds

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    4≤columnSum f L 7 ∧ columnSum f L 7≤9 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds t L m d e f g u v sixth lowFifth

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds

private theorem imported_twelve_first_ports
    (G U V E F gl gr el er fl fr al ar s un vn : Nat)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=(V+1)%10+(17+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 9 gl gr)
    (first : twelveOriginal[NgCell] E 0 1 V el er)
    (second : twelveOriginal[NgCell] F 1 0 E fl fr)
    (third : twelveOriginal[NgCell] 11 1 1 F al ar) :
    G=9 ∧ U=9 ∧ V=1 ∧ E=10 ∧ F=4 ∧
    gl=1 ∧ gr=0 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧
    al=1 ∧ ar=1 ∧ s=0 ∧ un=1 := by
  exact directTwelveOwn[twelve_first_ports] G U V E F gl gr el er fl fr al ar s un vn uBound vBound sBit unBit vnBit uReverse vReverse uEmission vEmission gCell first second third

#check imported_twelve_first_ports
#print axioms imported_twelve_first_ports

private theorem imported_twelve_second_large
    (T G U V E F A gl gr el er fl fr al ar s un vn : Nat)
    (tLower : 4≤T) (tUpper : T≤9)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(1+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 T gl gr)
    (first : twelveOriginal[NgCell] E 1 1 V el er)
    (second : twelveOriginal[NgCell] F 0 1 E fl fr)
    (third : twelveOriginal[NgCell] A 1 1 F al ar) :
    17≤A := by
  exact directTwelveOwn[twelve_second_large] T G U V E F A gl gr el er fl fr al ar s un vn tLower tUpper uBound vBound sBit unBit vnBit uReverse vReverse uEmission vEmission gCell first second third

#check imported_twelve_second_large
#print axioms imported_twelve_second_large

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qTwelve : columnSum e9 J 6=12) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne qSeventeen qTwelve

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.Audit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
set_option autoImplicit false
set_option Elab.async false

macro "auditNeutralOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_neutral_sixth_next_impossible
    (V E F A U G Z el er fl fr al ar gl gr vh vn uh : Nat)
    (first : neutralOriginal[NgCell] E 1 0 V el er)
    (second : neutralOriginal[NgCell] F 0 0 E fl fr)
    (third : neutralOriginal[NgCell] A 1 0 F al ar)
    (outer : neutralOriginal[NgCell] G 1 0 Z gl gr)
    (headLower : 4≤Z) (aLower : 4≤A)
    (vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1) (uhBit : uh≤1)
    (vReverse : vh=(V+vn)/10) (uReverse : 1=(U+uh)/10)
    (vGrow : U=(V+1)%10+vh) (uGrow : G=U%10) : False := by
  exact auditNeutralOwn[neutral_sixth_next_impossible] V E F A U G Z el er fl fr al ar gl gr vh vn uh first second third outer headLower aLower vBound vhBit vnBit uhBit vReverse uReverse vGrow uGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit.literal_neutral_sixth_next_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit.literal_neutral_sixth_next_impossible

private theorem literal_supplied_neutral_sixth_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (ten : columnSum v (L-2) 6=10) : False := by
  exact auditNeutralOwn[supplied_neutral_sixth_impossible] t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne ten

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit.literal_supplied_neutral_sixth_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit.literal_supplied_neutral_sixth_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    ((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.supplied_nonfull_B_high_fifth_non_neutral_sixth t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.supplied_nonfull_B_high_fifth_non_neutral_sixth
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.supplied_nonfull_B_high_fifth_non_neutral_sixth

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth.FullAudit


namespace P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
set_option autoImplicit false
set_option Elab.async false

macro "auditNineTailOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_grammar_nine_tail
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    ∃ k tail, n=k+1 ∧
      tail ∈ ZeroGapBSecond.language k ZeroGapBSecond.State.s10 ∧ z=9::tail := by
  exact auditNineTailOwn[grammar_nine_tail] n z member nine

#check P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.FullAudit.literal_grammar_nine_tail
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.FullAudit.literal_grammar_nine_tail

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.supplied_nonfull_B_low_fifth_nine_tail t L m d e f g u v sixth lowFifth

#check P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.supplied_nonfull_B_low_fifth_nine_tail
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.supplied_nonfull_B_low_fifth_nine_tail

end P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
set_option autoImplicit false
set_option Elab.async false

macro "auditForwardOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_forward_seventh_state
    (Vp U V G Z gl gr uh un vl vh vn vNext : Nat)
    (previous : Vp=6 ∨ Vp=15)
    (cell : forwardOriginal[NgCell] G 0 0 Z gl gr)
    (letters : Z=4 ∨ Z=7 ∨ Z=9)
    (uBound : U≤18) (uhBit : uh≤1) (unBit : un≤1)
    (uReverse : uh=(U+un)/10)
    (uGrow : G=(U+1)%10+(14+uh)%10)
    (vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vLow : vl=(Vp+1)/10) (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=9 ∧ G=4 ∧ Z=9 ∧ uh=0 ∧ un=0 ∧ gl=0 ∧ gr=1 ∧
    ((V=3 ∧ vh=0 ∧ vNext=0) ∨ (V=12 ∧ vh=1 ∧ vNext=1)) := by
  exact auditForwardOwn[forward_seventh_state] Vp U V G Z gl gr uh un vl vh vn vNext previous cell letters uBound uhBit unBit uReverse uGrow vBound vhBit vnBit vReverse vLow vNextLow vGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.FullAudit.literal_forward_seventh_state
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.FullAudit.literal_forward_seventh_state

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.supplied_nonfull_B_high_fifth_seventh_forward_history t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.supplied_nonfull_B_high_fifth_seventh_forward_history
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.supplied_nonfull_B_high_fifth_seventh_forward_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
set_option autoImplicit false
set_option Elab.async false

macro "auditFourteenThreeOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_fourteen_three_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : fourteenOriginal[NgCell] E 1 1 3 el er)
    (second : fourteenOriginal[NgCell] F 0 0 E fl fr)
    (third : fourteenOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(14+qh)%10) :
    E=11 ∧ F=5 ∧ A=12 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
    ((Q=7 ∧ qh=0 ∧ qNext=0) ∨ (Q=16 ∧ qh=1 ∧ qNext=1)) := by
  exact auditFourteenThreeOwn[fourteen_three_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit qnBit qReverse qNextLow qGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit.literal_fourteen_three_seventh_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit.literal_fourteen_three_seventh_ports

private theorem literal_fourteen_three_eighth_ports
    (E F A V U G Z el er fl fr al ar gl gr vh vn un : Nat)
    (first : fourteenOriginal[NgCell] E 1 0 V el er)
    (second : fourteenOriginal[NgCell] F 0 1 E fl fr)
    (third : fourteenOriginal[NgCell] A 1 0 F al ar)
    (outer : fourteenOriginal[NgCell] G 0 1 Z gl gr)
    (letters : Z=4 ∨ Z=7 ∨ Z=9) (aLower : 6≤A)
    (_uBound : U≤18) (_unBit : un≤1) (uReverse : 0=(U+un)/10)
    (_vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vGrow : U=V%10+(3+vh)%10)
    (uGrow : G=(U+1)%10+9) :
    E=7 ∧ F=13 ∧ A=6 ∧ V=15 ∧ U=9 ∧ G=9 ∧ Z=9 ∧
    el=0 ∧ er=0 ∧ fl=1 ∧ fr=1 ∧ al=0 ∧ ar=0 ∧
    gl=0 ∧ gr=1 ∧ un=0 := by
  exact auditFourteenThreeOwn[fourteen_three_eighth_ports] E F A V U G Z el er fl fr al ar gl gr vh vn un first second third outer letters aLower _uBound _unBit uReverse _vBound vhBit vnBit vReverse vGrow uGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit.literal_fourteen_three_eighth_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit.literal_fourteen_three_eighth_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (three : columnSum v (L-2) 7=3) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_three_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen three

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_three_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_three_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    ((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9)) ∧
    (columnSum e9 J 6=14 → columnSum v (L-2) 7=12) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_seventh_twelve t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_seventh_twelve
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.supplied_nonfull_B_high_fifth_fourteen_seventh_twelve

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible.FullAudit
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
set_option autoImplicit false
set_option Elab.async false

macro "auditFourOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_eighth_four_state
    (Vprev U V G gl gr vl vh vn un : Nat)
    (previous : (Vprev=3 ∧ vl=0) ∨ (Vprev=12 ∧ vl=1))
    (cell : fourOriginal[NgCell] G 0 1 4 gl gr)
    (vhBit : vh≤1)
    (uReverse : 0=(U+un)/10)
    (uGrow : G=(U+1)%10+9)
    (vReverse : vh=(V+vn)/10)
    (vGrow : U=(V+vl)%10+(Vprev+vh)%10) :
    U=2 ∧ G=12 ∧ gl=1 ∧ gr=0 ∧
    Vprev=12 ∧ vl=1 ∧ V=9 ∧ vh=0 ∧ vn=0 := by
  exact auditFourOwn[eighth_four_state] Vprev U V G gl gr vl vh vn un previous cell vhBit uReverse uGrow vReverse vGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit.literal_eighth_four_state
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit.literal_eighth_four_state

private theorem literal_eighth_four_following_state
    (U V G Z gl gr uh un vn : Nat)
    (cell : fourOriginal[NgCell] G 1 0 Z gl gr)
    (letters : Z=4 ∨ Z=7) (uhBit : uh≤1)
    (uReverse : uh=(U+un)/10)
    (vReverse : 0=(V+vn)/10)
    (uGrow : G=U%10+(2+uh)%10)
    (vGrow : U=(V+1)%10+9) :
    U=10 ∧ V=0 ∧ G=3 ∧ Z=7 ∧ gl=0 ∧ gr=0 ∧ uh=1 := by
  exact auditFourOwn[eighth_four_following_state] U V G Z gl gr uh un vn cell letters uhBit uReverse vReverse uGrow vGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit.literal_eighth_four_following_state
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit.literal_eighth_four_following_state

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (four : columnSum f L 8=4) :
    (((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9)) ∧
    (columnSum e9 J 6=14 → columnSum v (L-2) 7=12)) ∧
    columnSum u (L-1) 8=2 ∧ columnSum v (L-2) 8=9 ∧ columnSum g L 8=12 ∧
    columnSum v (L-2) 7=12 ∧
    DecimalDigits.carry (columnSum v (L-2)) 8=1 ∧
    DecimalDigits.carry (columnSum v (L-2)) (L-2-8)=0 ∧
    DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 9=0 ∧
    DecimalDigits.carry (columnSum v (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum g L) 9=1 ∧
    DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
    columnSum u (L-1) 9=10 ∧ columnSum v (L-2) 9=0 ∧
    columnSum g L 9=3 ∧ columnSum f L 9=7 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-9)=1 ∧
    DecimalDigits.carry (columnSum v (L-2)) 10=0 ∧
    DecimalDigits.carry (columnSum g L) 10=0 ∧
    DecimalDigits.carry (columnSum g L) (L-10)=0 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_profile t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_profile
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_profile

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14)
    (four : columnSum f L 8=4) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_fourteen_eighth_four_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_fourteen_eighth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_fourteen_eighth_four_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9)) ∧
    (columnSum e9 J 6=14 → columnSum v (L-2) 7=12)) ∧
    (columnSum f L 8=4 →
      columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=12) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_source_thirteen t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_source_thirteen
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.supplied_nonfull_B_high_fifth_eighth_four_source_thirteen

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile.FullAudit
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
set_option autoImplicit false
set_option Elab.async false

macro "auditThirteenFourOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_thirteen_four_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=5 ∧ F=2 ∧ A=10 ∧ el=0 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=6 ∧ qh=0 ∧ qNext=0) ∨ (Q=15 ∧ qh=1 ∧ qNext=1)) := by
  exact auditThirteenFourOwn[thirteen_four_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit.literal_thirteen_four_seventh_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit.literal_thirteen_four_seventh_ports

private theorem literal_thirteen_four_eighth_ports
    (E F A Q Qprev el er fl fr al ar low qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 9 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (previous : (Qprev=6 ∧ low=0) ∨ (Qprev=15 ∧ low=1))
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+low)/10)
    (qGrow : A=(Q+low)%10+(Qprev+qh)%10) :
    E=9 ∧ el=0 ∧ er=1 ∧
    ((F=14 ∧ A=16 ∧ fl=1 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
        Q=9 ∧ qh=1 ∧ qn=1 ∧ qNext=0) ∨
      (F=9 ∧ A=14 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
        ((Q=8 ∧ qh=0 ∧ qNext=0) ∨ (Q=17 ∧ qh=1 ∧ qNext=1)))) := by
  exact auditThirteenFourOwn[thirteen_four_eighth_ports] E F A Q Qprev el er fl fr al ar low qh qn qNext first second third previous _qBound qhBit _qnBit qReverse qNextLow qGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit.literal_thirteen_four_eighth_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit.literal_thirteen_four_eighth_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13)
    (four : columnSum f L 8=4) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (four : columnSum f L 8=4) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_four_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_four_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9)) ∧
    (columnSum e9 J 6=14 → columnSum v (L-2) 7=12)) ∧
    (columnSum f L 8=7 ∨ columnSum f L 8=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_seven_or_nine t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_seven_or_nine
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_seven_or_nine

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "fourteenTwelveOnePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_fourteen_twelve_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(14+qh)%10) :
    E=15 ∧ F=7 ∧ A=13 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
    ((Q=8 ∧ qh=0 ∧ qNext=0) ∨ (Q=17 ∧ qh=1 ∧ qNext=1)) := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check audited_fourteen_twelve_seventh_ports
#print axioms audited_fourteen_twelve_seventh_ports

private theorem audited_fourteen_twelve_one_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 1 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=10 ∧ F=15 ∧ A=7 ∧ el=1 ∧ er=0 ∧ fl=1 ∧ fr=0 ∧ al=0 ∧ ar=0 := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_one_eighth_ports] E F A el er fl fr al ar first second third

#check audited_fourteen_twelve_one_eighth_ports
#print axioms audited_fourteen_twelve_one_eighth_ports

private theorem audited_fourteen_twelve_seven_source_ports
    (Q7 Q8 low8 high7 high8 high9 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 7=(Q8+low8)%10+(Q7+high8)%10) :
    Q7=17 ∧ Q8=9 ∧ low8=1 ∧ high8=0 ∧ high9=0 := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_seven_source_ports] Q7 Q8 low8 high7 high8 high9 choices qBound h8Bit h9Bit reverse8 growth8

#check audited_fourteen_twelve_seven_source_ports
#print axioms audited_fourteen_twelve_seven_source_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (one : columnSum v (L-2) 8=1) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen twelve one

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (nine : columnSum f L 8=9) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    7≤m ∧ 23≤L ∧
    ∃ n z, m=n+7 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::z ∧
      ((columnSum f L 9=4 ∧ (columnSum f L 10=4 ∨ columnSum f L 10=7)) ∨
        (columnSum f L 9=7 ∧ columnSum f L 10=2) ∨ columnSum f L 9=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory

set_option autoImplicit false
set_option Elab.async false

macro "q14TenAuditPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem literal_fourteen_twelve_ten_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 10 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=14 ∧ F=17 ∧ A=8 ∧ el=1 ∧ er=1 ∧ fl=1 ∧ fr=0 ∧ al=0 ∧ ar=0 :=
  q14TenAuditPrivate[fourteen_twelve_ten_eighth_ports] E F A el er fl fr al ar first second third

example
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 10 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=14 ∧ F=17 ∧ A=8 ∧ el=1 ∧ er=1 ∧ fl=1 ∧ fr=0 ∧ al=0 ∧ ar=0 :=
  literal_fourteen_twelve_ten_eighth_ports E F A el er fl fr al ar first second third

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_fourteen_twelve_ten_eighth_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_fourteen_twelve_ten_eighth_ports

theorem literal_ten_ninth_outer_ports
    (V U G Z vh vn uh un gl gr : Nat)
    (cell : thirteenFourOriginal[NgCell] G 1 1 Z gl gr)
    (letters : Z=4 ∨ Z=7 ∨ Z=9)
    (vBound : V≤18) (vhBit : vh≤1) (_vnBit : vn≤1)
    (uhBit : uh≤1) (_unBit : un≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : uh=(U+un)/10)
    (vGrow : U=(V+1)%10+vh)
    (uGrow : G=U%10+4+uh) :
    gl=1 ∧
      ((Z=4 ∧ U=7 ∧ G=11 ∧ uh=0 ∧ gr=1 ∧
          ((V=6 ∧ vh=0) ∨ (V=15 ∧ vh=1))) ∨
        (Z=7 ∧ U=9 ∧ G=13 ∧ uh=0 ∧ un=0 ∧ gr=0 ∧
          ((V=8 ∧ vh=0) ∨ (V=17 ∧ vh=1))) ∨
        (Z=9 ∧ U=9 ∧ G=14 ∧ uh=1 ∧ un=1 ∧ gr=0 ∧
          ((V=8 ∧ vh=0) ∨ (V=17 ∧ vh=1)))) :=
  q14TenAuditPrivate[ten_ninth_outer_ports] V U G Z vh vn uh un gl gr cell letters vBound vhBit _vnBit uhBit _unBit vReverse uReverse vGrow uGrow

example
    (V U G Z vh vn uh un gl gr : Nat)
    (cell : thirteenFourOriginal[NgCell] G 1 1 Z gl gr)
    (letters : Z=4 ∨ Z=7 ∨ Z=9)
    (vBound : V≤18) (vhBit : vh≤1) (_vnBit : vn≤1)
    (uhBit : uh≤1) (_unBit : un≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : uh=(U+un)/10)
    (vGrow : U=(V+1)%10+vh)
    (uGrow : G=U%10+4+uh) :
    gl=1 ∧
      ((Z=4 ∧ U=7 ∧ G=11 ∧ uh=0 ∧ gr=1 ∧
          ((V=6 ∧ vh=0) ∨ (V=15 ∧ vh=1))) ∨
        (Z=7 ∧ U=9 ∧ G=13 ∧ uh=0 ∧ un=0 ∧ gr=0 ∧
          ((V=8 ∧ vh=0) ∨ (V=17 ∧ vh=1))) ∨
        (Z=9 ∧ U=9 ∧ G=14 ∧ uh=1 ∧ un=1 ∧ gr=0 ∧
          ((V=8 ∧ vh=0) ∨ (V=17 ∧ vh=1)))) :=
  literal_ten_ninth_outer_ports V U G Z vh vn uh un gl gr cell letters vBound vhBit _vnBit uhBit _unBit vReverse uReverse vGrow uGrow

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_ten_ninth_outer_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_ten_ninth_outer_ports

theorem literal_ten_ninth_inner_ports
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 0 F al ar)
    (vCases : V=6 ∨ V=15 ∨ V=8 ∨ V=17) :
    (V=6 ∧ E=12 ∧ F=5 ∧ A=2 ∧
      el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=0 ∧ ar=1) ∨
    (V=15 ∧ E=17 ∧ F=8 ∧ A=4 ∧
      el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ al=0 ∧ ar=0) ∨
    (V=8 ∧ E=13 ∧ F=6 ∧ A=3 ∧
      el=1 ∧ er=1 ∧ fl=0 ∧ fr=0 ∧ al=0 ∧ ar=0) ∨
    (V=17 ∧ E=18 ∧ F=8 ∧ A=4 ∧
      el=1 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=0 ∧ ar=0) :=
  q14TenAuditPrivate[ten_ninth_inner_ports] E F A V el er fl fr al ar first second third vCases

example
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 0 F al ar)
    (vCases : V=6 ∨ V=15 ∨ V=8 ∨ V=17) :
    (V=6 ∧ E=12 ∧ F=5 ∧ A=2 ∧
      el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=0 ∧ ar=1) ∨
    (V=15 ∧ E=17 ∧ F=8 ∧ A=4 ∧
      el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ al=0 ∧ ar=0) ∨
    (V=8 ∧ E=13 ∧ F=6 ∧ A=3 ∧
      el=1 ∧ er=1 ∧ fl=0 ∧ fr=0 ∧ al=0 ∧ ar=0) ∨
    (V=17 ∧ E=18 ∧ F=8 ∧ A=4 ∧
      el=1 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=0 ∧ ar=0) :=
  literal_ten_ninth_inner_ports E F A V el er fl fr al ar first second third vCases

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_ten_ninth_inner_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit.literal_ten_ninth_inner_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ↔
    ((((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9))) ∧
     ((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    7≤m ∧ 23≤L ∧
    ∃ n z, m=n+7 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::z ∧
      ((columnSum f L 9=4 ∧ (columnSum f L 10=4 ∨ columnSum f L 10=7)) ∨
        (columnSum f L 9=7 ∧ columnSum f L 10=2) ∨ columnSum f L 9=9))) ∧
     (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12 ∧
    columnSum v (L-2) 8=10) ∧
     (columnSum e6 (L-2) 8=14 ∧ columnSum e7 (L-2) 8=17 ∧
    columnSum e8 (L-2) 8=8 ∧ columnSum u (L-1) 8=4 ∧
    columnSum g L 8=14 ∧ columnSum f L 8=9) ∧
     (DecimalDigits.carry (columnSum e6 (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) (L-2-9)=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-9)=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 9=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-9)=0 ∧
    DecimalDigits.carry (columnSum v (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum u (L-1)) 9=0 ∧
    DecimalDigits.carry (columnSum g L) 9=1 ∧
    DecimalDigits.carry (columnSum g L) (L-9)=1) ∧
     (DecimalDigits.carry (columnSum u (L-1)) 10=0 ∧
    DecimalDigits.carry (columnSum g L) 10=1) ∧
     (columnSum f L 9≠7) ∧
     ((columnSum f L 9=4 ∧ (columnSum f L 10=4 ∨ columnSum f L 10=7) ∧
      columnSum u (L-1) 9=7 ∧ columnSum g L 9=11 ∧
      DecimalDigits.carry (columnSum u (L-1)) (L-1-9)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-10)=1 ∧
      ((columnSum v (L-2) 9=6 ∧ DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=0) ∨
        (columnSum v (L-2) 9=15 ∧ DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1))) ∨
    (columnSum f L 9=9 ∧ columnSum u (L-1) 9=9 ∧ columnSum g L 9=14 ∧
      DecimalDigits.carry (columnSum u (L-1)) (L-1-9)=1 ∧
      DecimalDigits.carry (columnSum u (L-1)) (L-1-10)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-10)=0 ∧
      ((columnSum v (L-2) 9=8 ∧ DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=0) ∨
        (columnSum v (L-2) 9=17 ∧ DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1)))) ∧
     ((columnSum v (L-2) 9=6 ∧ columnSum e6 (L-2) 9=12 ∧
      columnSum e7 (L-2) 9=5 ∧ columnSum e8 (L-2) 9=2 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=1) ∨
    (columnSum v (L-2) 9=15 ∧ columnSum e6 (L-2) 9=17 ∧
      columnSum e7 (L-2) 9=8 ∧ columnSum e8 (L-2) 9=4 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=0) ∨
    (columnSum v (L-2) 9=8 ∧ columnSum e6 (L-2) 9=13 ∧
      columnSum e7 (L-2) 9=6 ∧ columnSum e8 (L-2) 9=3 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=0) ∨
    (columnSum v (L-2) 9=17 ∧ columnSum e6 (L-2) 9=18 ∧
      columnSum e7 (L-2) 9=8 ∧ columnSum e8 (L-2) 9=4 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=0))) := by
  constructor
  · intro h
    exact ⟨h.previous,h.tail,h.selection,h.eighth,h.next_eighth,h.ninth_ordinary,h.not_seven,h.ninth_outer,h.ninth_inner⟩
  · rintro ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩
    exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (ten : columnSum v (L-2) 8=10) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.supplied_nonfull_B_high_fifth_fourteen_twelve_ten_ninth_history t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen twelve ten

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.supplied_nonfull_B_high_fifth_fourteen_twelve_ten_ninth_history
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.supplied_nonfull_B_high_fifth_fourteen_twelve_ten_ninth_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory.CompleteAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.CompleteAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory


macro "tenPrefixAuditOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem literal_ten_q_tenth_choices
    (Q7 Q8 Q9 low8 low9 high8 high9 high10 A9 : Nat)
    (previous : (Q7=8 ∧ low8=0) ∨ (Q7=17 ∧ low8=1))
    (q8Bound : Q8≤18) (q9Bound : Q9≤18)
    (h8Bit : high8≤1) (h9Bit : high9≤1) (_h10Bit : high10≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (reverse9 : high9=(Q9+high10)/10)
    (nextLow : low9=(Q8+low8)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (growth9 : A9=(Q9+low9)%10+(Q8+high9)%10)
    (aCases : A9=2 ∨ A9=3 ∨ A9=4) :
    (((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13))) :=
  tenPrefixAuditOwn[ten_q_tenth_choices] Q7 Q8 Q9 low8 low9 high8 high9 high10 A9 previous q8Bound q9Bound h8Bit h9Bit _h10Bit reverse8 reverse9 nextLow growth8 growth9 aCases

example
    (Q7 Q8 Q9 low8 low9 high8 high9 high10 A9 : Nat)
    (previous : (Q7=8 ∧ low8=0) ∨ (Q7=17 ∧ low8=1))
    (q8Bound : Q8≤18) (q9Bound : Q9≤18)
    (h8Bit : high8≤1) (h9Bit : high9≤1) (_h10Bit : high10≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (reverse9 : high9=(Q9+high10)/10)
    (nextLow : low9=(Q8+low8)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (growth9 : A9=(Q9+low9)%10+(Q8+high9)%10)
    (aCases : A9=2 ∨ A9=3 ∨ A9=4) :
    (((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13))) :=
  literal_ten_q_tenth_choices Q7 Q8 Q9 low8 low9 high8 high9 high10 A9 previous q8Bound q9Bound h8Bit h9Bit _h10Bit reverse8 reverse9 nextLow growth8 growth9 aCases

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.CompleteAudit.literal_ten_q_tenth_choices
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.CompleteAudit.literal_ten_q_tenth_choices

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    (((columnSum e9 J 7=8 ∨ columnSum e9 J 7=17) ∧ columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=2 ∨ columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=11 ∨ columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 7=17 ∧ columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=11 ∨ columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9] :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.supplied_fourteen_twelve_ten_tenth_prefix t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.supplied_fourteen_twelve_ten_tenth_prefix
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.supplied_fourteen_twelve_ten_tenth_prefix

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.CompleteAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "tenTenthPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_ten_four_seven_terminal
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (four : z.getD 0 0=4) (seven : z.getD 1 0=7) :
    n=1 ∧ z=[4,7,12] := by
  exact tenTenthPrivate[ten_four_seven_terminal] n z member four seven

#check audited_ten_four_seven_terminal
#print axioms audited_ten_four_seven_terminal

private theorem audited_ten_q_ninth_coordinate
    (Q7 Q8 Q9 low8 low9 high9 next9 A : Nat)
    (choice :
      ((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13)))
    (lower8 : low8=(Q7+1)/10)
    (lower9 : low9=(Q8+low8)/10)
    (nextBit : next9≤1) (highBit : high9≤1)
    (reverse9 : high9=(Q9+next9)/10)
    (growth9 : A=(Q9+low9)%10+(Q8+high9)%10) :
    (A=2 → Q9=2 ∨ Q9=11) ∧
      (A=3 → Q9=3 ∨ Q9=12) ∧
      (A=4 → Q9=4 ∨ Q9=13) := by
  exact tenTenthPrivate[ten_q_ninth_coordinate] Q7 Q8 Q9 low8 low9 high9 next9 A choice lower8 lower9 nextBit highBit reverse9 growth9

#check audited_ten_q_ninth_coordinate
#print axioms audited_ten_q_ninth_coordinate

private theorem audited_ten_q_tenth_bounds
    (Q9 Q10 low high A : Nat)
    (highBit : high≤1)
    (growth : A=(Q10+low)%10+(Q9+high)%10) :
    ((Q9=2 ∨ Q9=11) → A≤12) ∧
      ((Q9=4 ∨ Q9=13) → 3≤A) := by
  exact tenTenthPrivate[ten_q_tenth_bounds] Q9 Q10 low high A highBit growth

#check audited_ten_q_tenth_bounds
#print axioms audited_ten_q_tenth_bounds

private theorem audited_ten_three_high_cells_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 1 F al ar)
    (small : A≤12) : E=9 ∧ F=9 ∧ A=9 ∧ V=0 := by
  exact tenTenthPrivate[ten_three_high_cells_small] E F A V el er fl fr al ar first second third small

#check audited_ten_three_high_cells_small
#print axioms audited_ten_three_high_cells_small

private theorem audited_ten_zero_chain_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 0 F al ar) : A≤2 := by
  exact tenTenthPrivate[ten_zero_chain_small] E F A V el er fl fr al ar first second third

#check audited_ten_zero_chain_small
#print axioms audited_ten_zero_chain_small

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (four : columnSum f L 9=4) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible t L m J b j d e f g u v e6 e7 e8 e9 history four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.FullAudit


open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBFourteenEightZeroTenthRankBoundAudit

macro "eightZeroRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows eightZeroRankOwn[rankTree] (fastLongPred 10) :=
  eightZeroRankOwn[all_rows_checked]
#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (eightZeroRankOwn[initialWords]).all (checkInitial eightZeroRankOwn[rankTree] 0) = true :=
  eightZeroRankOwn[initials]
#check audited_initials
#print axioms audited_initials

example : eightZeroRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,14,8,0,2],
    [10,12,18,11,17,17,14,8,0,3],
    [10,12,18,11,17,17,14,8,0,4],
    [10,12,18,11,17,17,14,8,0,11],
    [10,12,18,11,17,17,14,8,0,12],
    [10,12,18,11,17,17,14,8,0,13]] := rfl

example
    (n c : Nat) (q : List Nat)
    (choice : (c=2 ∨ c=3 ∨ c=4 ∨ c=11 ∨ c=12 ∨ c=13))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,14,8,0,c] q) : n≤0 :=
  P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound
end NonfullBFourteenEightZeroTenthRankBoundAudit

namespace NonfullBFourteenEightZeroTenthActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L c : Nat) (d : Nat → Nat)
    (late : 30≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : (c=2 ∨ c=3 ∨ c=4 ∨ c=11 ∨ c=12 ∨ c=13))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,14,8,0,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry.actual_fourteen_eight_zero_tenth_family_impossible t L c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry.actual_fourteen_eight_zero_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry.actual_fourteen_eight_zero_tenth_family_impossible
end NonfullBFourteenEightZeroTenthActualAncestryAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
open P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    (FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9] := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
open P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen

macro "olderOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_original_sixth_values
    (Q E F G el er fl fr gl gr : Nat)
    (choices : Q=7 ∨ Q=8 ∨ Q=16 ∨ Q=17)
    (first : highFifthOriginalCell[NgCell] E 1 1 Q el er)
    (second : highFifthOriginalCell[NgCell] F 0 0 E fl fr)
    (third : highFifthOriginalCell[NgCell] G 1 0 F gl gr) :
    ((G=2 ∨ G=3) ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=1) ∨
    (G=4 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ gl=0 ∧ gr=0) ∨
    (G=9 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ gl=1 ∧ gr=0) := by
  exact fourteenOlderOriginal[high_sixth_terminal_values] Q E F G el er fl fr gl gr choices first second third

#check audited_original_sixth_values
#print axioms audited_original_sixth_values

private theorem audited_older_fourteen_sixth
    (E F el er fl fr gl gr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 14 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] 1 0 0 F gl gr) :
    E=6 ∧ F=3 ∧ el=0 ∧ er=1 ∧ fl=0 ∧ fr=0 ∧ gl=0 ∧ gr=1 := by
  exact olderOwn[older_fourteen_sixth] E F el er fl fr gl gr first second third

#check audited_older_fourteen_sixth
#print axioms audited_older_fourteen_sixth

private theorem audited_older_seventeen_seventh
    (E F G el er fl fr gl gr : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 17 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] G 0 1 F gl gr) :
    E=18 ∧ F=9 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=0 ∧ gr=1 ∧
      ((G=9 ∧ gl=0) ∨ (G=14 ∧ gl=1)) := by
  exact olderOwn[older_seventeen_seventh] E F G el er fl fr gl gr first second third

#check audited_older_seventeen_seventh
#print axioms audited_older_seventeen_seventh

private theorem audited_older_zero_nine_eighth
    (Q E F G b el er fl fr gl gr : Nat)
    (lowBit : b≤1)
    (first : thirteenFourOriginal[NgCell] E 1 1 Q el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] G b 1 F gl gr) :
    (Q=0 → E=9 ∧ F=4 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ gl=1 ∧
      ((b=0 ∧ G=12 ∧ gr=0) ∨ (b=1 ∧ G=11 ∧ gr=1))) ∧
    (Q=9 → E=14 ∧ F=7 ∧ el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ G=13 ∧ gl=1 ∧
      ((b=0 ∧ gr=1) ∨ (b=1 ∧ gr=0))) := by
  exact olderOwn[older_zero_nine_eighth] Q E F G b el er fl fr gl gr lowBit first second third

#check audited_older_zero_nine_eighth
#print axioms audited_older_zero_nine_eighth

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    ((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0))) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts.refine_supplied_fourteen_twelve_ten_earlier_ports t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts.refine_supplied_fourteen_twelve_ten_earlier_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts.refine_supplied_fourteen_twelve_ten_earlier_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "fourteenTraceOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_older_three_ninth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr) :
    E=11 ∧ F=15 ∧ el=1 ∧ er=0 ∧
      fl=1 ∧ fr=1 := by
  exact fourteenTraceOwn[older_three_ninth] E F el er fl fr first second

#check audited_older_three_ninth
#print axioms audited_older_three_ninth

private theorem audited_older_one_tenth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 1 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=0 ∧ F=9 ∧ el=0 ∧ er=0 ∧
      fl=1 ∧ fr=1 := by
  exact fourteenTraceOwn[older_one_tenth] E F el er fl fr first second

#check audited_older_one_tenth
#print axioms audited_older_one_tenth

private theorem audited_older_five_eleventh
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 5 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=2 ∧ F=10 ∧ el=0 ∧ er=1 ∧
      fl=1 ∧ fr=1 := by
  exact fourteenTraceOwn[older_five_eleventh] E F el er fl fr first second

#check audited_older_five_eleventh
#print axioms audited_older_five_eleventh

private theorem audited_older_two_twelfth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 2 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=11 ∧ F=15 ∧ el=1 ∧ er=0 ∧
      fl=1 ∧ fr=0 := by
  exact fourteenTraceOwn[older_two_twelfth] E F el er fl fr first second

#check audited_older_two_twelfth
#print axioms audited_older_two_twelfth

private theorem audited_older_three_thirteenth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr) :
    E=1 ∧ F=0 ∧ el=0 ∧ er=0 ∧
      fl=0 ∧ fr=0 := by
  exact fourteenTraceOwn[older_three_thirteenth] E F el er fl fr first second

#check audited_older_three_thirteenth
#print axioms audited_older_three_thirteenth

private theorem audited_older_trace_terminal
    (G lo hi : Nat → Nat)
    (initial :
      (G 7=9 ∧ G 8=12 ∧ lo 9=1 ∧ hi 9=0) ∨
      (G 7=14 ∧ G 8=11 ∧ lo 9=1 ∧ hi 9=1))
    (ninth : thirteenFourOriginal[NgCell] (G 9) (lo 9) (hi 9) 15 (lo 10) (hi 10))
    (tenth : thirteenFourOriginal[NgCell] (G 10) (lo 10) (hi 10) 9 (lo 11) (hi 11))
    (eleventh : thirteenFourOriginal[NgCell] (G 11) (lo 11) (hi 11) 10 (lo 12) (hi 12))
    (twelfth : thirteenFourOriginal[NgCell] (G 12) (lo 12) (hi 12) 15 (lo 13) (hi 13))
    (thirteenth : thirteenFourOriginal[NgCell] (G 13) (lo 13) (hi 13) 0 (lo 14) (hi 14)) :
    (G 7=9 ∧ G 8=12 ∧ G 9=7 ∧ G 10=4 ∧ G 11=15 ∧ G 12=7 ∧ G 13=0 ∧
      lo 14=0 ∧ hi 14=0) ∨
    (G 7=14 ∧ G 8=11 ∧ G 9=17 ∧ G 10=4 ∧ G 11=5 ∧ G 12=7 ∧ G 13=10 ∧
      lo 14=1 ∧ hi 14=0) ∨
    (G 7=14 ∧ G 8=11 ∧ G 9=17 ∧ G 10=9 ∧ G 11=4 ∧ G 12=17 ∧ G 13=9 ∧
      lo 14=1 ∧ hi 14=1) := by
  exact fourteenTraceOwn[older_trace_terminal] G lo hi initial ninth tenth eleventh twelfth thirteenth

#check audited_older_trace_terminal
#print axioms audited_older_trace_terminal

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    (((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      ((wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∧
          DecimalDigits.carry (columnSum gg J) 14=0 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=0) ∨
        (wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
          DecimalDigits.carry (columnSum gg J) 14=1 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=0) ∨
        (wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,9,4,17,9] ∧
          DecimalDigits.carry (columnSum gg J) 14=1 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=1)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.refine_supplied_fourteen_accepting_trace_earlier_ports t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.refine_supplied_fourteen_accepting_trace_earlier_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.refine_supplied_fourteen_accepting_trace_earlier_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.FullAudit

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBCorrelatedEarlierFourteenRankBoundAudit

macro "correlatedEarlierRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows correlatedEarlierRankOwn[rankTree] (fastLongPred 14) :=
  correlatedEarlierRankOwn[all_rows_checked]
#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (correlatedEarlierRankOwn[initialWords]).all
      (checkInitial correlatedEarlierRankOwn[rankTree] 0) = true :=
  correlatedEarlierRankOwn[initials]
#check audited_initials
#print axioms audited_initials

example : correlatedEarlierRankOwn[initialWords] =
    [[1,6,9,11,9,4,1,9,12,7,4,15,7,0],
     [1,6,9,11,9,4,1,14,11,17,9,4,17,9]] := rfl

example
    (n : Nat) (p q : Word)
    (choice : p=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨ p=[1,6,9,11,9,4,1,14,11,17,9,4,17,9])
    (path : BackPath (LongEdge 14) n p q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound n p q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
end NonfullBCorrelatedEarlierFourteenRankBoundAudit

namespace NonfullBCorrelatedEarlierFourteenActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat)
    (late : 46≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨
      wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,9,4,17,9]) : False :=
  @P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible t L d late canonical choice

#check P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible
end NonfullBCorrelatedEarlierFourteenActualAncestryAudit

namespace NonfullBHighFifthFourteenAcceptingTraceUniqueEarlierAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    (((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
    t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
end NonfullBHighFifthFourteenAcceptingTraceUniqueEarlierAudit


namespace NonfullBSelectedEarlierFourteenParentRanksAudit

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

macro "selectedW2Original[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

def audited_rejectedParents : List Word := rejectedParents
def audited_survivingParents : List Word := survivingParents

theorem audited_all_rows_checked :
    CheckedRows selectedW2Original[rankTree] (fastLongPred 14) := by
  exact selectedW2Original[all_rows_checked]

theorem audited_initials :
    rejectedParents.all (checkInitial selectedW2Original[rankTree] 3) = true := by
  exact selectedW2Original[initials]

theorem audited_parent_partition :
    (fastLongPred 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10]).all
      (fun p => decide (p ∈ rejectedParents ∨ p ∈ survivingParents)) = true := by
  exact selectedW2Original[parent_partition]

example
    (n : Nat) (p q : Word) (rejected : p ∈ rejectedParents)
    (path : BackPath (LongEdge 14) n p q) : n≤3 := by
  exact rejected_parent_paths_bound n p q rejected path

example
    (p : Word)
    (edge : LongEdge 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10] p) :
    p ∈ rejectedParents ∨ p ∈ survivingParents := by
  exact w2_parent_alternatives p edge

#check audited_rejectedParents
#print axioms audited_rejectedParents
#check audited_survivingParents
#print axioms audited_survivingParents
#check audited_all_rows_checked
#print axioms audited_all_rows_checked
#check audited_initials
#print axioms audited_initials
#check audited_parent_partition
#print axioms audited_parent_partition
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives

end NonfullBSelectedEarlierFourteenParentRanksAudit


namespace NonfullBSelectedEarlierFourteenActualParentAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks

set_option autoImplicit false
set_option Elab.async false

theorem audited_head_one_factory
    (t L : Nat) (d : Nat → Nat) (ht : 0<t) (hL : 2≤L)
    (hd : Canonical (orbit 196 t) d L) (hhead : columnSum d L 0=1) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  exact Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
    t L d ht hL hd hhead

theorem audited_actual_recent_prefix_predecessors
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat, BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
    t L k n d positive past wide canonical

theorem audited_actual_longCompatible
    (q : Nat → Nat) (L k : Nat) (ad : Admissible L q) (positive : 0<k) (room : k≤L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) := by
  exact SevenColumnProjection.actual_longCompatible q L k ad positive room

theorem audited_projectK_congr
    (k : Nat) (q r : Nat → Nat) (L : Nat)
    (same : ∀ i,i<L → q i=r i) : projectK k q L=projectK k r L := by
  exact Agent124.PrefixK.projectK_congr k q r L same

theorem audited_projectK_long
    (k : Nat) (q : Nat → Nat) (L : Nat) (room : k≤L) :
    projectK k q L=wordPrefix q k := by
  exact Agent124.PrefixK.projectK_long k q L room

theorem audited_prefix_value
    (q : Nat → Nat) (k : Nat) (w : List Nat)
    (word : wordPrefix q k=w) (i : Nat) (room : i<k) :
    q i=w.getD i 0 := by
  exact Direct196Overflow.ZeroGapBWhole.prefix_value q k w word i room

example
    (t L : Nat) (d : Nat → Nat)
    (late : 50≤t) (room : 15≤L)
    (canonical : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10]) :
    Canonical (orbit 196 t) d L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 14 ∈ survivingParents := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent t L d late room canonical word

#check audited_head_one_factory
#print axioms audited_head_one_factory
#check audited_actual_recent_prefix_predecessors
#print axioms audited_actual_recent_prefix_predecessors
#check audited_actual_longCompatible
#print axioms audited_actual_longCompatible
#check audited_projectK_congr
#print axioms audited_projectK_congr
#check audited_projectK_long
#print axioms audited_projectK_long
#check audited_prefix_value
#print axioms audited_prefix_value
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent

end NonfullBSelectedEarlierFourteenActualParentAudit


namespace NonfullBFourteenAcceptingTracePredecessorAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent

set_option autoImplicit false
set_option Elab.async false

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    (((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0 :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
    t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    ((((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0 ∧
      ∃ hh K, Canonical (orbit 196 (((((t-5)-4)-2)-1)-1)) hh K ∧
        K+1=J ∧
        nextWidth (columnSum hh K) K=J ∧
        (∀ i,i<J → nextColumns (columnSum hh K) K i=columnSum gg J i) ∧
        DecimalDigits.carry (columnSum hh K) K=1 ∧
        wordPrefix (columnSum hh K) 14 ∈ survivingParents :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor
    t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor

end NonfullBFourteenAcceptingTracePredecessorAudit

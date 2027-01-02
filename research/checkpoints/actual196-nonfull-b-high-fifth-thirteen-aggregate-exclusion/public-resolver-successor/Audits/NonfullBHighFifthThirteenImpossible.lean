import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
import P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
import P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthCorrelatedSixthHistory
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenFourteenRestriction
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceTwelveExclusion
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSixth
import P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
import P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound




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

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.FullAudit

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

macro "thirteenThreeTenPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) := by
  exact thirteenThreeTenPrivate[thirteen_three_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check audited_thirteen_three_seventh_ports
#print axioms audited_thirteen_three_seventh_ports

private theorem audited_thirteen_three_ten_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 10 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar) :
    E=5 ∧ F=12 ∧ A=15 ∧ el=0 ∧ er=0 ∧ fl=1 ∧ fr=1 ∧ al=1 ∧ ar=1 := by
  exact thirteenThreeTenPrivate[thirteen_three_ten_eighth_ports] E F A el er fl fr al ar first second third

#check audited_thirteen_three_ten_eighth_ports
#print axioms audited_thirteen_three_ten_eighth_ports

private theorem audited_thirteen_three_fifteen_source_ports
    (Q7 Q8 low8 high7 high8 high9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 15=(Q8+low8)%10+(Q7+high8)%10) :
    Q7=5 ∧ Q8=9 ∧ low8=0 ∧ high8=1 ∧ high9=1 := by
  exact thirteenThreeTenPrivate[thirteen_three_fifteen_source_ports] Q7 Q8 low8 high7 high8 high9 choices qBound h8Bit h9Bit reverse8 growth8

#check audited_thirteen_three_fifteen_source_ports
#print axioms audited_thirteen_three_fifteen_source_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (ten : columnSum v (L-2) 8=10) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three ten

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.FullAudit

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


open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenOneTenthRankBoundAudit

macro "oneTenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows oneTenRankOwn[rankTree] (fastLongPred 10) :=
  oneTenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (oneTenRankOwn[initialWords]).all (checkInitial oneTenRankOwn[rankTree] 3) = true :=
  oneTenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example : oneTenRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,13,5,9,3],
    [10,12,18,11,17,17,13,5,9,4],
    [10,12,18,11,17,17,13,5,18,3],
    [10,12,18,11,17,17,13,5,18,4],
    [10,12,18,11,17,17,13,5,18,12],
    [10,12,18,11,17,17,13,5,18,13],
    [10,12,18,11,17,17,13,14,18,3],
    [10,12,18,11,17,17,13,14,18,4],
    [10,12,18,11,17,17,13,14,18,12],
    [10,12,18,11,17,17,13,14,18,13]] := rfl

example
    (n a b c : Nat) (q : List Nat)
    (choice : ((a=5 ∧ b=9 ∧ (c=3 ∨ c=4)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=3 ∨ c=4 ∨ c=12 ∨ c=13))))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound n a b c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound

end NonfullBThirteenOneTenthRankBoundAudit

namespace NonfullBThirteenOneTenthActualAncestryAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L a b c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : ((a=5 ∧ b=9 ∧ (c=3 ∨ c=4)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=3 ∨ c=4 ∨ c=12 ∨ c=13))))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,a,b,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry.actual_thirteen_one_tenth_family_impossible t L a b c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry.actual_thirteen_one_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry.actual_thirteen_one_tenth_family_impossible

end NonfullBThirteenOneTenthActualAncestryAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.FullAudit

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry

macro "thirteenOnePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_one_source_ports
    (Q7 Q8 low8 high7 high8 high9 low9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 14=(Q8+low8)%10+(Q7+high8)%10)
    (nextLow : low9=(Q8+low8)/10) :
    (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1) := by
  exact thirteenOnePrivate[thirteen_three_one_source_ports] Q7 Q8 low8 high7 high8 high9 low9 choices qBound h8Bit h9Bit reverse8 growth8 nextLow

#check audited_thirteen_three_one_source_ports
#print axioms audited_thirteen_three_one_source_ports

private theorem audited_thirteen_three_one_ninth_flat_values
    (E F A V U G T el er fl fr al ar gl gr vh vn uh un : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (outer : thirteenFourOriginal[NgCell] G 1 1 T gl gr)
    (vhBit : vh≤1) (vnBit : vn≤1) (uhBit : uh≤1) (unBit : un≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : uh=(U+un)/10)
    (vGrow : U=V%10+(1+vh)%10)
    (uGrow : G=U%10+(4+uh)%10)
    (letters : T=4 ∨ T=7 ∨ T=9) : A=12 ∨ A=13 := by
  exact thirteenOnePrivate[thirteen_three_one_ninth_flat_values] E F A V U G T el er fl fr al ar gl gr vh vn uh un first second third outer vhBit vnBit uhBit unBit vReverse uReverse vGrow uGrow letters

#check audited_thirteen_three_one_ninth_flat_values
#print axioms audited_thirteen_three_one_ninth_flat_values

private theorem audited_thirteen_three_one_ninth_source_choices
    (Q7 Q8 Q9 low9 high9 qn A : Nat)
    (previous : (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1))
    (qnBit : qn≤1) (highBit : high9≤1)
    (reverse9 : high9=(Q9+qn)/10)
    (growth9 : A=(Q9+low9)%10+(Q8+high9)%10)
    (values : A=12 ∨ A=13) :
    (Q7=5 ∧ Q8=9 ∧ (Q9=3 ∨ Q9=4)) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ (Q9=3 ∨ Q9=4 ∨ Q9=12 ∨ Q9=13)) := by
  exact thirteenOnePrivate[thirteen_three_one_ninth_source_choices] Q7 Q8 Q9 low9 high9 qn A previous qnBit highBit reverse9 growth9 values

#check audited_thirteen_three_one_ninth_source_choices
#print axioms audited_thirteen_three_one_ninth_source_choices

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (one : columnSum v (L-2) 8=1) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three one

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.FullAudit


open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenFiveNineTenthRankBoundAudit

macro "tenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows tenRankOwn[rankTree] (fastLongPred 10) :=
  tenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    ([14,15] : List Nat).all (fun c =>
      checkInitial tenRankOwn[rankTree] 3 [10,12,18,11,17,17,13,5,9,c]) = true :=
  tenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example
    (n c : Nat) (q : List Nat)
    (choice : c=14 ∨ c=15)
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,5,9,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound

end NonfullBThirteenFiveNineTenthRankBoundAudit

namespace NonfullBThirteenFiveNineTenthActualAncestryAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : c=14 ∨ c=15)
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,5,9,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible t L c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible

end NonfullBThirteenFiveNineTenthActualAncestryAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.FullAudit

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry

macro "thirteenSixPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_six_ninth_choice
    (Q E F A V U G T el er fl fr al ar gl gr vh vn un qn : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar)
    (outer : thirteenFourOriginal[NgCell] G 0 1 T gl gr)
    (vhBit : vh≤1) (vnBit : vn≤1) (unBit : un≤1) (qnBit : qn≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : 0=(U+un)/10)
    (qReverse : 1=(Q+qn)/10)
    (qGrow : A=Q%10)
    (vGrow : U=V%10+(6+vh)%10)
    (uGrow : G=(U+1)%10+9)
    (letters : T=4 ∨ T=7 ∨ T=9) : Q=14 ∨ Q=15 := by
  exact thirteenSixPrivate[thirteen_three_six_ninth_choice] Q E F A V U G T el er fl fr al ar gl gr vh vn un qn first second third outer vhBit vnBit unBit qnBit vReverse uReverse qReverse qGrow vGrow uGrow letters

#check audited_thirteen_three_six_ninth_choice
#print axioms audited_thirteen_three_six_ninth_choice

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (six : columnSum v (L-2) 8=6) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three six

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.FullAudit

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

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (fifteen : columnSum v (L-2) 8=15) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three fifteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.FullAudit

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

private theorem imported_thirteen_four_seventh_ports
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
  exact thirteenPortsEarlier[thirteen_four_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check imported_thirteen_four_seventh_ports
#print axioms imported_thirteen_four_seventh_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12) :
    columnSum e6 (L-2) 7=5 ∧ columnSum e7 (L-2) 7=2 ∧
    columnSum e8 (L-2) 7=10 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 8=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-8)=1 ∧
    ((columnSum e9 J 7=6 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=0 ∧
        DecimalDigits.carry (columnSum e9 J) 8=0) ∨
      (columnSum e9 J 7=15 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=1 ∧
        DecimalDigits.carry (columnSum e9 J) 8=1)) ∧
    columnSum e8 (L-2) 8≤16 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen twelve

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.FullAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "thirteenNineOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_twelve_nine_eighth_values
    (G U V gl gr un vh vn : Nat)
    (outer : thirteenFourOriginal[NgCell] G 0 1 9 gl gr)
    (uReverse : 0=(U+un)/10)
    (uGrow : G=(U+1)%10+9)
    (_vBound : V≤18) (vhBit : vh≤1) (_vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vGrow : U=(V+1)%10+(12+vh)%10) :
    V=1 ∨ V=6 ∨ V=10 ∨ V=15 := by
  exact thirteenNineOwn[twelve_nine_eighth_values] G U V gl gr un vh vn outer uReverse uGrow _vBound vhBit _vnBit vReverse vGrow

#check literal_twelve_nine_eighth_values
#print axioms literal_twelve_nine_eighth_values

private theorem literal_thirteen_twelve_nine_eighth_contradiction
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (choices : V=1 ∨ V=6 ∨ V=10 ∨ V=15)
    (aUpper : A≤16) : False := by
  exact thirteenNineOwn[thirteen_twelve_nine_eighth_contradiction] E F A V el er fl fr al ar first second third choices aUpper

#check literal_thirteen_twelve_nine_eighth_contradiction
#print axioms literal_thirteen_twelve_nine_eighth_contradiction

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12)
    (nine : columnSum f L 8=9) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen twelve nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.FullAudit

namespace NonfullBHighFifthThirteenThreeNineImpossibleAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (nine : columnSum f L 8=9) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible.supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible.supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible.supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible

end NonfullBHighFifthThirteenThreeNineImpossibleAudit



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





/-! Complete imported applications; no copied candidate proof. -/
set_option autoImplicit false
set_option Elab.async false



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












open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine

set_option autoImplicit false
set_option Elab.async false





























namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.FullAudit

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory

macro "sevenOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem imported_grammar_ten_state_seven_terminal
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (seven : z.getD 0 0=7) : n=0 ∧ z=[7,2] :=
  sevenOwn[grammar_ten_state_seven_terminal] n z member seven

example
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (seven : z.getD 0 0=7) : n=0 ∧ z=[7,2] :=
  @imported_grammar_ten_state_seven_terminal n z member seven

#check imported_grammar_ten_state_seven_terminal
#print axioms imported_grammar_ten_state_seven_terminal

private theorem imported_seven_eighth_growing_ports
    (Vp vl V U un vh vn vNext : Nat)
    (previous : (Vp=3 ∧ vl=0) ∨ (Vp=12 ∧ vl=1))
    (uReverse : 0=(U+un)/10)
    (uGrow : 13=(U+1)%10+9)
    (vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=3 ∧
      ((V=0 ∧ vh=0 ∧ vNext=0) ∨
        (Vp=12 ∧ V=9 ∧ vh=1 ∧ vn=1 ∧ vNext=1)) :=
  sevenOwn[seven_eighth_growing_ports] Vp vl V U un vh vn vNext previous uReverse uGrow vBound vhBit vnBit vReverse vNextLow vGrow

example
    (Vp vl V U un vh vn vNext : Nat)
    (previous : (Vp=3 ∧ vl=0) ∨ (Vp=12 ∧ vl=1))
    (uReverse : 0=(U+un)/10)
    (uGrow : 13=(U+1)%10+9)
    (vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=3 ∧
      ((V=0 ∧ vh=0 ∧ vNext=0) ∨
        (Vp=12 ∧ V=9 ∧ vh=1 ∧ vn=1 ∧ vNext=1)) :=
  @imported_seven_eighth_growing_ports Vp vl V U un vh vn vNext previous uReverse uGrow vBound vhBit vnBit vReverse vNextLow vGrow

#check imported_seven_eighth_growing_ports
#print axioms imported_seven_eighth_growing_ports

private theorem imported_seven_ninth_growing_ports
    (Vp vl V U uh un vh vn vNext : Nat)
    (previous : (Vp=0 ∧ vl=0) ∨ (Vp=9 ∧ vl=1 ∧ vh=1))
    (uhBit : uh≤1) (unBit : un≤1) (vhBit : vh≤1) (vnBit : vn≤1)
    (uReverse : uh=(U+un)/10)
    (uGrow : 10=U%10+(3+uh)%10)
    (vBound : V≤18)
    (vReverse : vh=(V+vn)/10)
    (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=7 ∧ uh=0 ∧
      ((Vp=0 ∧ V=7 ∧ vh=0 ∧ vNext=0) ∨
        (V=16 ∧ vh=1 ∧ vNext=1)) :=
  sevenOwn[seven_ninth_growing_ports] Vp vl V U uh un vh vn vNext previous uhBit unBit vhBit vnBit uReverse uGrow vBound vReverse vNextLow vGrow

example
    (Vp vl V U uh un vh vn vNext : Nat)
    (previous : (Vp=0 ∧ vl=0) ∨ (Vp=9 ∧ vl=1 ∧ vh=1))
    (uhBit : uh≤1) (unBit : un≤1) (vhBit : vh≤1) (vnBit : vn≤1)
    (uReverse : uh=(U+un)/10)
    (uGrow : 10=U%10+(3+uh)%10)
    (vBound : V≤18)
    (vReverse : vh=(V+vn)/10)
    (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=7 ∧ uh=0 ∧
      ((Vp=0 ∧ V=7 ∧ vh=0 ∧ vNext=0) ∨
        (V=16 ∧ vh=1 ∧ vNext=1)) :=
  @imported_seven_ninth_growing_ports Vp vl V U uh un vh vn vNext previous uhBit unBit vhBit vnBit uReverse uGrow vBound vReverse vNextLow vGrow

#check imported_seven_ninth_growing_ports
#print axioms imported_seven_ninth_growing_ports

example (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (previous : (((NonfullBSixthHistory t L m d e f g u v ∧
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
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9))
    (eighth_seven : columnSum f L 8=7)
    (gap_exact : m=6)
    (terminal_word : wordPrefix (columnSum f L) 10=[2,17,14,9,9,9,9,9,7,2])
    (ninth_two : columnSum f L 9=2)
    (third_eighth : columnSum g L 8=13)
    (third_lower_nine : DecimalDigits.carry (columnSum g L) 9=1)
    (third_reverse_nine : DecimalDigits.carry (columnSum g L) (L-9)=1)
    (third_ninth : columnSum g L 9=10)
    (third_lower_ten : DecimalDigits.carry (columnSum g L) 10=1)
    (third_reverse_ten : DecimalDigits.carry (columnSum g L) (L-10)=1)
    (fourth_eighth : columnSum u (L-1) 8=3)
    (fourth_lower_nine : DecimalDigits.carry (columnSum u (L-1)) 9=0)
    (fourth_ninth : columnSum u (L-1) 9=7)
    (fourth_reverse_nine : DecimalDigits.carry (columnSum u (L-1)) (L-1-9)=0)
    (fourth_lower_ten : DecimalDigits.carry (columnSum u (L-1)) 10=0)
    (fifth_eighth_cases : (columnSum v (L-2) 8=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-8)=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) 9=0) ∨
    (columnSum v (L-2) 7=12 ∧ columnSum v (L-2) 8=9 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-8)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) 9=1))
    (fifth_ninth_cases : (columnSum v (L-2) 8=0 ∧ columnSum v (L-2) 9=7 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) 10=0) ∨
    (columnSum v (L-2) 9=16 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) 10=1))
    : EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.EighthSevenForwardHistory.mk t L m J b j d e f g u v e6 e7 e8 e9
    previous eighth_seven gap_exact terminal_word ninth_two third_eighth third_lower_nine third_reverse_nine third_ninth third_lower_ten third_reverse_ten fourth_eighth fourth_lower_nine fourth_ninth fourth_reverse_nine fourth_lower_ten fifth_eighth_cases fifth_ninth_cases

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.EighthSevenForwardHistory
#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.EighthSevenForwardHistory.mk
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.EighthSevenForwardHistory.mk

example (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat) :
    EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ↔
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
    (columnSum f L 8=7) ∧
    (m=6) ∧
    (wordPrefix (columnSum f L) 10=[2,17,14,9,9,9,9,9,7,2]) ∧
    (columnSum f L 9=2) ∧
    (columnSum g L 8=13) ∧
    (DecimalDigits.carry (columnSum g L) 9=1) ∧
    (DecimalDigits.carry (columnSum g L) (L-9)=1) ∧
    (columnSum g L 9=10) ∧
    (DecimalDigits.carry (columnSum g L) 10=1) ∧
    (DecimalDigits.carry (columnSum g L) (L-10)=1) ∧
    (columnSum u (L-1) 8=3) ∧
    (DecimalDigits.carry (columnSum u (L-1)) 9=0) ∧
    (columnSum u (L-1) 9=7) ∧
    (DecimalDigits.carry (columnSum u (L-1)) (L-1-9)=0) ∧
    (DecimalDigits.carry (columnSum u (L-1)) 10=0) ∧
    ((columnSum v (L-2) 8=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-8)=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) 9=0) ∨
    (columnSum v (L-2) 7=12 ∧ columnSum v (L-2) 8=9 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-8)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) 9=1)) ∧
    ((columnSum v (L-2) 8=0 ∧ columnSum v (L-2) 9=7 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=0 ∧
      DecimalDigits.carry (columnSum v (L-2)) 10=0) ∨
    (columnSum v (L-2) 9=16 ∧
      DecimalDigits.carry (columnSum v (L-2)) (L-2-9)=1 ∧
      DecimalDigits.carry (columnSum v (L-2)) 10=1)) := by
  constructor
  · intro h
    exact ⟨h.previous,h.eighth_seven,h.gap_exact,h.terminal_word,h.ninth_two,h.third_eighth,h.third_lower_nine,h.third_reverse_nine,h.third_ninth,h.third_lower_ten,h.third_reverse_ten,h.fourth_eighth,h.fourth_lower_nine,h.fourth_ninth,h.fourth_reverse_nine,h.fourth_lower_ten,h.fifth_eighth_cases,h.fifth_ninth_cases⟩
  · rintro ⟨previous,eighth_seven,gap_exact,terminal_word,ninth_two,third_eighth,third_lower_nine,third_reverse_nine,third_ninth,third_lower_ten,third_reverse_ten,fourth_eighth,fourth_lower_nine,fourth_ninth,fourth_reverse_nine,fourth_lower_ten,fifth_eighth_cases,fifth_ninth_cases⟩
    exact ⟨previous,eighth_seven,gap_exact,terminal_word,ninth_two,third_eighth,third_lower_nine,third_reverse_nine,third_ninth,third_lower_ten,third_reverse_ten,fourth_eighth,fourth_lower_nine,fourth_ninth,fourth_reverse_nine,fourth_lower_ten,fifth_eighth_cases,fifth_ninth_cases⟩

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7) :
    EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.supplied_nonfull_B_high_fifth_eighth_seven_forward_history t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.supplied_nonfull_B_high_fifth_eighth_seven_forward_history
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.supplied_nonfull_B_high_fifth_eighth_seven_forward_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory.FullAudit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.FullAudit

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory

macro "sevenRestrictionOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private abbrev NgCell (x lo hi y a b : Nat) : Prop :=
  sevenRestrictionOriginal[NgCell] x lo hi y a b

example (x lo hi y a b : Nat) :
    NgCell x lo hi y a b ↔
      x≤18 ∧ a≤1 ∧ b≤1 ∧ a=(x+lo)/10 ∧ hi=(x+b)/10 ∧
        y+10*(a+hi)=2*x+lo+b := Iff.rfl

private theorem imported_direct_ng_zero_one_zero (x a b : Nat)
    (h : NgCell x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 :=
  sevenRestrictionOriginal[ng_zero_one_zero] x a b h

example (x a b : Nat)
    (h : NgCell x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 :=
  @imported_direct_ng_zero_one_zero x a b h

#check imported_direct_ng_zero_one_zero
#print axioms imported_direct_ng_zero_one_zero

private theorem imported_direct_eighteen_one_one_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 18=lowDigit A 1+lowDigit A z) :
    A=18 ∧ z=1 ∧ SevenColumn.carry A 1=1 :=
  sevenRestrictionC01[eighteen_one_one_ports] A z _hA hz rev emit

example
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 18=lowDigit A 1+lowDigit A z) :
    A=18 ∧ z=1 ∧ SevenColumn.carry A 1=1 :=
  @imported_direct_eighteen_one_one_ports A z _hA hz rev emit

#check imported_direct_eighteen_one_one_ports
#print axioms imported_direct_eighteen_one_one_ports

private theorem imported_direct_nongrowing_eighteen_upper_one_impossible
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 18 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) : False :=
  Actual196FourteenSourceNineReturnSlice.nongrowing_eighteen_upper_one_impossible a z ha hz hy hv

example
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 18 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) : False :=
  @imported_direct_nongrowing_eighteen_upper_one_impossible a z ha hz hy hv

#check imported_direct_nongrowing_eighteen_upper_one_impossible
#print axioms imported_direct_nongrowing_eighteen_upper_one_impossible

private theorem imported_original_one_one_eighteen_cell
    (x a z : Nat)
    (cell : sevenRestrictionOriginal[NgCell] x 1 1 18 a z) : x=18 :=
  sevenRestrictionOwn[original_one_one_eighteen_cell] x a z cell

example
    (x a z : Nat)
    (cell : sevenRestrictionOriginal[NgCell] x 1 1 18 a z) : x=18 :=
  @imported_original_one_one_eighteen_cell x a z cell

#check imported_original_one_one_eighteen_cell
#print axioms imported_original_one_one_eighteen_cell

private theorem imported_original_zero_one_eighteen_cell_false
    (x a z : Nat)
    (cell : sevenRestrictionOriginal[NgCell] x 0 1 18 a z) : False :=
  sevenRestrictionOwn[original_zero_one_eighteen_cell_false] x a z cell

example
    (x a z : Nat)
    (cell : sevenRestrictionOriginal[NgCell] x 0 1 18 a z) : False :=
  @imported_original_zero_one_eighteen_cell_false x a z cell

#check imported_original_zero_one_eighteen_cell_false
#print axioms imported_original_zero_one_eighteen_cell_false

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13)
    (twelve : columnSum v (L-2) 7=12)
    (seven : columnSum f L 8=7) : False :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_thirteen_twelve_seven_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen twelve seven

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_thirteen_twelve_seven_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_thirteen_twelve_seven_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7) :
    EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
      ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=3) ∨
        (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12)) :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_eighth_seven_cases t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_eighth_seven_cases
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.supplied_nonfull_B_high_fifth_eighth_seven_cases

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction.FullAudit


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


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenRestriction
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "sevenFourteenNextPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_original_one_one_nine_cell
    (x a z : Nat)
    (cell : sevenOriginal[NgCell] x 1 1 9 a z) :
    x=14 ∧ a=1 ∧ z=0 := by
  exact sevenFourteenNextPrivate[original_one_one_nine_cell] x a z cell

#check audited_original_one_one_nine_cell
#print axioms audited_original_one_one_nine_cell

private theorem audited_fourteen_seven_nine_source_ninth_ports
    (Q7 Q8 Q9 low8 low9 low10 high7 high8 high9 high10 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (q8Bound : Q8≤18) (q9Bound : Q9≤18)
    (h8Bit : high8≤1) (h9Bit : high9≤1) (h10Bit : high10≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (nextLow9 : low9=(Q8+low8)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (reverse9 : high9=(Q9+high10)/10)
    (nextLow10 : low10=(Q9+low9)/10)
    (growth9 : 1=(Q9+low9)%10+(Q8+high9)%10) :
    ((Q8=0 ∧ low9=0) ∨ (Q8=9 ∧ low9=1 ∧ high9=1)) ∧
      ((Q9=1 ∧ low10=0) ∨ (Q9=10 ∧ low10=1)) := by
  exact sevenFourteenNextPrivate[fourteen_seven_nine_source_ninth_ports] Q7 Q8 Q9 low8 low9 low10 high7 high8 high9 high10 choices q8Bound q9Bound h8Bit h9Bit h10Bit reverse8 nextLow9 growth8 reverse9 nextLow10 growth9

#check audited_fourteen_seven_nine_source_ninth_ports
#print axioms audited_fourteen_seven_nine_source_ninth_ports

private theorem audited_fourteen_seven_nine_tenth_strip
    (V E F A el er fl fr al ar : Nat)
    (first : sevenOriginal[NgCell] E 0 1 V el er)
    (second : sevenOriginal[NgCell] F 0 0 E fl fr)
    (third : sevenOriginal[NgCell] A 0 1 F al ar)
    (upper : A≤11) : V=16 ∨ V=17 := by
  exact sevenFourteenNextPrivate[fourteen_seven_nine_tenth_strip] V E F A el er fl fr al ar first second third upper

#check audited_fourteen_seven_nine_tenth_strip
#print axioms audited_fourteen_seven_nine_tenth_strip

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14)
    (seven : columnSum f L 8=7)
    (nine : columnSum v (L-2) 8=9) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_fourteen_seven_nine_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen seven nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_fourteen_seven_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_fourteen_seven_nine_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7) :
    EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
      columnSum v (L-2) 8=0 ∧
      ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=3) ∨
        (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_eighth_seven_fifth_zero t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_eighth_seven_fifth_zero
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.supplied_nonfull_B_high_fifth_eighth_seven_fifth_zero

private theorem audited_original_nine_one_one_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 9=lowDigit A 1+lowDigit A z) :
    A=14 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
  exact sevenNextC01[nine_one_one_ports] A z _hA hz rev emit

#check audited_original_nine_one_one_ports
#print axioms audited_original_nine_one_one_ports

example (m : Nat) : ZeroGapB.source m = 5 :: 15 :: (List.replicate m 9 ++ [15,5]) := by
  rfl

#check ZeroGapB.source
#print axioms ZeroGapB.source

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible.FullAudit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open SevenColumn
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) :
    (EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
      columnSum v (L-2) 8=0 ∧
      ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=3) ∨
        (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12))) ∧
    (((columnSum e9 J 7=5 ∧ columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2)) ∨
      ((columnSum e9 J 7=5 ∨ columnSum e9 J 7=14) ∧
        columnSum e9 J 8=18 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2 ∨
          columnSum e9 J 9=10 ∨ columnSum e9 J 9=11)))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,13,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9] ∧
    Canonical (orbit 196 (((t-5)-3)-1)) e9 J ∧
    33≤((t-5)-3)-1 :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family

private theorem imported_thirteen_three_one_source_ports
    (Q7 Q8 low8 high7 high8 high9 low9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 14=(Q8+low8)%10+(Q7+high8)%10)
    (nextLow : low9=(Q8+low8)/10) :
    (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1) :=
  sevenThirteenOne[thirteen_three_one_source_ports] Q7 Q8 low8 high7 high8 high9 low9 choices qBound h8Bit h9Bit reverse8 growth8 nextLow

#check imported_thirteen_three_one_source_ports
#print axioms imported_thirteen_three_one_source_ports

private theorem imported_growing_source_balance (A B p a z r : Nat)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+B = SevenColumn.lowDigit a p + SevenColumn.lowDigit (A+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = B+9*z ∧ SevenColumn.carry a p = z :=
  Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance A B p a z r hB hB8 hp ha hz hr hy hv hreverse

#check imported_growing_source_balance
#print axioms imported_growing_source_balance

private theorem imported_ng_zero_zero_zero (x a b : Nat)
    (h : thirteenFourOriginal[NgCell] x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 :=
  thirteenFourOriginal[ng_zero_zero_zero] x a b h

#check imported_ng_zero_zero_zero
#print axioms imported_ng_zero_zero_zero

private theorem imported_ng_zero_one_zero (x a b : Nat)
    (h : thirteenFourOriginal[NgCell] x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 :=
  thirteenFourOriginal[ng_zero_one_zero] x a b h

#check imported_ng_zero_one_zero
#print axioms imported_ng_zero_one_zero

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.FullAudit


namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.ActualAttachmentAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open SevenColumn
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

set_option autoImplicit false
set_option Elab.async false

example
    (t L a b c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,a,b,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible t L a b c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.ActualAttachmentAudit


open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenSevenTenthRankBoundAudit

macro "sevenTenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows sevenTenRankOwn[rankTree] (fastLongPred 10) :=
  sevenTenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (sevenTenRankOwn[initialWords]).all (checkInitial sevenTenRankOwn[rankTree] 3) = true :=
  sevenTenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example : sevenTenRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,13,5,9,1],
    [10,12,18,11,17,17,13,5,9,2],
    [10,12,18,11,17,17,13,5,18,1],
    [10,12,18,11,17,17,13,5,18,2],
    [10,12,18,11,17,17,13,5,18,10],
    [10,12,18,11,17,17,13,5,18,11],
    [10,12,18,11,17,17,13,14,18,1],
    [10,12,18,11,17,17,13,14,18,2],
    [10,12,18,11,17,17,13,14,18,10],
    [10,12,18,11,17,17,13,14,18,11]] := rfl

example
    (n a b c : Nat) (q : List Nat)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound n a b c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound

end NonfullBThirteenSevenTenthRankBoundAudit

namespace NonfullBThirteenSevenTenthActualAncestryAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L a b c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,a,b,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible t L a b c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible

end NonfullBThirteenSevenTenthActualAncestryAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.DirectSeventhAudit

set_option autoImplicit false
set_option Elab.async false

private theorem imported_thirteen_three_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) :=
  sevenThirteenEarlier[thirteen_three_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

example
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) :=
  @imported_thirteen_three_seventh_ports E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check imported_thirteen_three_seventh_ports
#print axioms imported_thirteen_three_seventh_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.DirectSeventhAudit

namespace NonfullBHighFifthThirteenImpossibleAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible

end NonfullBHighFifthThirteenImpossibleAudit

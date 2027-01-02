import P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction
import Lean.PrivateName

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

namespace P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.Audit

macro "nonfullZeroCarryOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private abbrev NgCell (x lo hi y a b : Nat) : Prop :=
  nonfullLargeOneCell[NgCell] x lo hi y a b

private theorem imported_grammar_state_ten_head_small
    (m : Nat) (w : List Nat)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s10) :
    w.getD 0 0≤9 := by
  exact nonfullZeroCarryOwn[grammar_state_ten_head_small] m w member

#check imported_grammar_state_ten_head_small
#print axioms imported_grammar_state_ten_head_small

private theorem imported_grammar_after_three_nines_small
    (m : Nat) (w : List Nat) (room : 4≤m)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (firstNine : w.getD 1 0=9) (secondNine : w.getD 2 0=9)
    (thirdNine : w.getD 3 0=9) : w.getD 4 0≤9 := by
  exact nonfullZeroCarryOwn[grammar_after_three_nines_small] m w room member firstNine secondNine thirdNine

#check imported_grammar_after_three_nines_small
#print axioms imported_grammar_after_three_nines_small

private theorem imported_backward_zero_seventeen_sixth_ports
    (E F A el er fl fr al ar : Nat)
    (first : nonfullLargeOneCell[NgCell] E 0 1 17 el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    E=18 ∧ el=1 ∧ er=1 ∧ F=9 ∧ fl=0 ∧ fr=0 ∧
      A=14 ∧ al=1 ∧ ar=0 := by
  exact nonfullZeroCarryOwn[backward_zero_seventeen_sixth_ports] E F A el er fl fr al ar first second third

#check imported_backward_zero_seventeen_sixth_ports
#print axioms imported_backward_zero_seventeen_sixth_ports

private theorem imported_coupled_seventh_upper
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=(V+1)%10+(17+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 1 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 0 F al ar) : A≤3 := by
  exact nonfullZeroCarryOwn[coupled_seventh_upper] T G U V E F A gl gr el er fl fr al ar s tSmall uBound vBound sBit gCell uEmission vEmission first second third

#check imported_coupled_seventh_upper
#print axioms imported_coupled_seventh_upper

private theorem imported_supplied_zero_carry_seventeen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0)
    (seventeen : columnSum v (L-2) 5=17) : False := by
  exact nonfullZeroCarryOwn[supplied_zero_carry_seventeen_impossible] t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry seventeen

#check imported_supplied_zero_carry_seventeen_impossible
#print axioms imported_supplied_zero_carry_seventeen_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    columnSum v (L-2) 5=8 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_sixth_eight t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry

#check P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_sixth_eight
#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_sixth_eight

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

private theorem original_supplied_nonfull_B_second_sixth_nine
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v) :
    columnSum f L 5=9 := by
  exact @P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth

#check original_supplied_nonfull_B_second_sixth_nine
#print axioms original_supplied_nonfull_B_second_sixth_nine

private theorem original_supplied_nonfull_B_low_fifth_sixth_ports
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
  exact @P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling.supplied_nonfull_B_low_fifth_sixth_ports t L m d e f g u v sixth nine lowFifth

#check original_supplied_nonfull_B_low_fifth_sixth_ports
#print axioms original_supplied_nonfull_B_low_fifth_sixth_ports

private theorem imported_backward_zero_eight_sixth_ports
    (E F A el er fl fr al ar : Nat)
    (first : nonfullLargeOneCell[NgCell] E 0 1 8 el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    E=14 ∧ el=1 ∧ er=0 ∧ F=7 ∧ fl=0 ∧ fr=0 ∧
      A=13 ∧ al=1 ∧ ar=0 := by
  exact nonfullZeroCarryOwn[backward_zero_eight_sixth_ports] E F A el er fl fr al ar first second third

#check imported_backward_zero_eight_sixth_ports
#print axioms imported_backward_zero_eight_sixth_ports

private theorem imported_coupled_zero_eight_seventh_range
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (_vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(8+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 0 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    A=9 ∨ A=10 ∨ A=11 := by
  exact nonfullZeroCarryOwn[coupled_zero_eight_seventh_range] T G U V E F A gl gr el er fl fr al ar s tSmall uBound _vBound sBit gCell uEmission vEmission first second third

#check imported_coupled_zero_eight_seventh_range
#print axioms imported_coupled_zero_eight_seventh_range

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    columnSum v (L-2) 5=8 ∧
    columnSum e9 J 5=6+9*DecimalDigits.carry (columnSum e9 J) (J-5) ∧
    DecimalDigits.carry (columnSum e9 J) 6=
      DecimalDigits.carry (columnSum e9 J) (J-5) ∧
    (columnSum e9 J 6=3+9*DecimalDigits.carry (columnSum e9 J) (J-6) ∨
     columnSum e9 J 6=4+9*DecimalDigits.carry (columnSum e9 J) (J-6) ∨
     columnSum e9 J 6=5+9*DecimalDigits.carry (columnSum e9 J) (J-6)) ∧
    DecimalDigits.carry (columnSum e9 J) 7=
      DecimalDigits.carry (columnSum e9 J) (J-6) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_seventh_ports t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry

#check P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_seventh_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_seventh_ports

private theorem original_ng_old_inverse
    (x lo hi y a b : Nat) (h : NgCell x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi := by
  exact nonfullLargeOneCell[ng_old_inverse] x lo hi y a b h positive bound notNine lobit

#check original_ng_old_inverse
#print axioms original_ng_old_inverse

private theorem imported_coupled_zero_eight_seventh_small
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (_vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(8+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 0 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 0 F al ar) :
    A≤1 := by
  exact nonfullZeroCarryOwn[coupled_zero_eight_seventh_small] T G U V E F A gl gr el er fl fr al ar s tSmall uBound _vBound sBit gCell uEmission vEmission first second third

#check imported_coupled_zero_eight_seventh_small
#print axioms imported_coupled_zero_eight_seventh_small

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry

#check P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_impossible

end P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.Audit

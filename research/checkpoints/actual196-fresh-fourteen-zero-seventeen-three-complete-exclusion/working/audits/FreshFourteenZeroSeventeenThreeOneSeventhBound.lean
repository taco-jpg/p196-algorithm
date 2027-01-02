import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal SevenColumnProjection Direct196Nongrowth
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
    (((FreshFourteenSmallFourthPortsData b s r W ∧
      6≤ActualWidth b ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      ActualColumns (b+1) 4=9 ∧
      ActualColumns s 4=9 ∧
      (ActualColumns b 4=9 ∨ ActualColumns b 4=18) ∧
      (ActualColumns b 4=9 →
        carry (ActualColumns b) (ActualWidth b-4)=0 ∧
        carry (ActualColumns b) (ActualWidth b-5)=0) ∧
      (ActualColumns b 4=18 →
        carry (ActualColumns b) (ActualWidth b-4)=1) ∧
      (wordPrefix (ActualColumns b) 5=[14,3,11,0,9] ∨
        wordPrefix (ActualColumns b) 5=[14,3,11,0,18]) ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      ActualColumns r 4≤9) ∧
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    11≤ActualWidth b ∧
    (ActualColumns b 5=6 ∨ ActualColumns b 5=15) ∧
    (ActualColumns b 6=7 ∨ ActualColumns b 6=16) ∧
    ActualColumns (b+1) 5=15 ∧ ActualColumns (b+1) 6=13 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-6)=1 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
    ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-7)=1) ∧ ActualColumns r 7≤3 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound.supplied_zero_seventeen_three_one_seventh_le_three b s r W ports zero seventeen three one

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound.supplied_zero_seventeen_three_one_seventh_le_three

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
    ((FreshFourteenSmallFourthPortsData b s r W ∧
      6≤ActualWidth b ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      ActualColumns (b+1) 4=9 ∧
      ActualColumns s 4=9 ∧
      (ActualColumns b 4=9 ∨ ActualColumns b 4=18) ∧
      (ActualColumns b 4=9 →
        carry (ActualColumns b) (ActualWidth b-4)=0 ∧
        carry (ActualColumns b) (ActualWidth b-5)=0) ∧
      (ActualColumns b 4=18 →
        carry (ActualColumns b) (ActualWidth b-4)=1) ∧
      (wordPrefix (ActualColumns b) 5=[14,3,11,0,9] ∨
        wordPrefix (ActualColumns b) 5=[14,3,11,0,18]) ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      ActualColumns r 4≤9) ∧
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    11≤ActualWidth b ∧
    (ActualColumns b 5=6 ∨ ActualColumns b 5=15) ∧
    (ActualColumns b 6=7 ∨ ActualColumns b 6=16) ∧
    ActualColumns (b+1) 5=15 ∧ ActualColumns (b+1) 6=13 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-6)=1 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
    ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-7)=1 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory.supplied_zero_seventeen_three_one_earlier b s r W ports zero seventeen three one

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory.supplied_zero_seventeen_three_one_earlier

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) :
    nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) :=
  @FoldedDecimal.folded_emission_overflow q L i hi hc

#print axioms FoldedDecimal.folded_emission_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_delay_update q L i hi hs

#print axioms FoldedDecimal.folded_delay_update

namespace SourceThreeOneBoundPrivateAudit
macro "threeBoundPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem seventh_large_profile_contract
    (e en u uh un v vn x xn y yn z : Nat)
    (eLower : 6≤e)
    (eBit : en≤1) (uBit : un≤1) (vBit : vn≤1)
    (xBit : xn≤1) (yBit : yn≤1)
    (eReverse : 0=(e+en)/10)
    (uMap : u=(e+1)%10+(e+en)%10)
    (uReverse : uh=(u+un)/10)
    (vMap : v=u%10+(7+uh)%10)
    (vReverse : 1=(v+vn)/10)
    (xMap : x=v%10+(v+vn)%10)
    (xReverse : 1=(x+xn)/10)
    (yMap : y=x%10+(x+xn)%10)
    (yReverse : 1=(y+yn)/10)
    (zMap : z=(y+1)%10+(y+yn)%10)
    (large : 4≤z) :
    u=9 ∧ un=1 ∧ v=17 ∧ vn=1 ∧ x=15 ∧ xn=1 :=
  threeBoundPrivate[seventh_large_profile] e en u uh un v vn x xn y yn z eLower eBit uBit vBit xBit yBit eReverse uMap uReverse vMap vReverse xMap xReverse yMap yReverse zMap large

#print axioms SourceThreeOneBoundPrivateAudit.seventh_large_profile_contract

end SourceThreeOneBoundPrivateAudit

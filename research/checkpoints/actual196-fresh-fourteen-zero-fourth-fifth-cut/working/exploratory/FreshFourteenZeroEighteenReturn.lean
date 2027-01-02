import P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthRestriction
import P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn

/-! SOURCE_ONLY_UNCOMPILED.
The zero-fourth origin and source-fourth-eighteen arm of the SAME
original return. The full supplied records are retained before the
new four-cut correlation and terminal trace. No later return is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroEighteenReturn

open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthRestriction
open P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def ZeroEighteenData (b s r W L : Nat) (Q B : Nat → Nat) : Prop :=
  FreshFourteenSmallFourthPortsData b s r W ∧
  ReturnRows (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
  ReturnInteriorAt (ActualWidth r) W
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2 ∧
  ZeroFourthCarryRestriction b s r ∧
  ActualColumns b 3=0 ∧ ActualColumns r 3=18 ∧ ActualColumns r 2=9 ∧
  carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
  carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
  carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
  carry (ActualColumns (s+3)) (ActualWidth r-4)=1 ∧
  EighteenReturnTrace L (ActualColumns (r+1)) (ActualColumns (r+2)) Q B

theorem refine_supplied_zero_eighteen_return
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0) (eighteen : ActualColumns r 3=18) :
    ZeroEighteenData b s r W L Q B := by
  have cells := ports.1.1.2.2.1
  have dBit := cells.middleCuts.nextReflectedBound
  have eBit := cells.vCuts.nextReflectedBound
  have kBit := cells.xCuts.nextReflectedBound
  have lBit := cells.yCuts.nextReflectedBound
  obtain ⟨_atTen,_sourceHigh,_sourceNext,_middle,_middleNext,_middleHigh,
    _current,_vThird,_terminalThird,zeroPorts,_one,_two,_three,_four⟩ :=
    ports.2 (by omega)
  obtain ⟨_u,_v,_x,_xHigh,_y,_yHigh,rThird,rFourth⟩ := zeroPorts zero
  have dOne : carry (ActualColumns (b+1)) (ActualWidth s-4)=1 := by omega
  have eOne : carry (ActualColumns (s+1)) (ActualWidth r-4)=1 := by omega
  have kOne : carry (ActualColumns (s+2)) (ActualWidth r-4)=1 := by omega
  have lOne : carry (ActualColumns (s+3)) (ActualWidth r-4)=1 := by omega
  have notNeutral : ¬(ActualColumns r 2=9 ∧ ActualColumns r 3=9) := by
    intro neutral
    have last := neutral.2
    omega
  have oldRestriction := refine_supplied_zero_fourth_carries
    b s r W L Q B ports rows event notNeutral zero
  have trace := supplied_source_nine_eighteen_trace
    (ActualWidth r) W L (ActualColumns r) (ActualColumns (r+1))
    (ActualColumns (r+2)) Q B rows event rThird eighteen
  exact ⟨ports,rows,event,oldRestriction,zero,eighteen,rThird,
    dOne,eOne,kOne,lOne,trace⟩

#print axioms refine_supplied_zero_eighteen_return

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroEighteenReturn

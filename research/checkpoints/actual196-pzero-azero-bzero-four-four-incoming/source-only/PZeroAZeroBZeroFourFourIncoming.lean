import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar

/-! Actual incoming attachment for the remaining [12,7,4,4] branch.
Every selected predecessor retains the complete accepted physical maps.
This file does not assert exclusion of the surviving branch. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private theorem extend_four
    (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=u at h3
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,u,q 4]
  rw [h0,h1,h2,h3]

def SelectedIncoming
    (t L : Nat) (d e : Nat → Nat) (K u x : Nat)
    (f : Nat → Nat) (H W n : Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 4≤K ∧
  nextWidth (columnSum e K) K=L ∧
  (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
  DecimalDigits.carry (columnSum e K) K=1 ∧ u<2 ∧ 0≤u ∧
  wordPrefix (columnSum e K) 4=[10,18,8+0+9*u,x] ∧
  OverflowTail [10,17+0,9] (segment (columnSum e K) 1 3) 10 1 1 ∧
  SameNongrowingFourStep (t-1) K e f H
    [10,18,8+0+9*u,x] [5,9,4+4*u+0,W] ∧
  W<19 ∧ n<2 ∧ SevenColumn.carry W n=u-0 ∧
  x=lowDigit W 0+lowDigit W n

def IncomingFourFourHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K u x f H W n,
    SelectedIncoming t L d e K u x f H W n ∧ 5≤K ∧ 5≤H ∧
    ExactSourceAndCuts u W (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) ∧
    wordPrefix (columnSum f H) 5=[5,9,4+4*u,W,columnSum f H 4]

theorem selected_incoming_preserves_accepted
    (t L : Nat) (d e : Nat → Nat) (K u x : Nat)
    (f : Nat → Nat) (H W n : Nat)
    (history : SelectedIncoming t L d e K u x f H W n) :
    OneTenHighGrowingPrevious t L 0 9 d ∧
    AZeroTenPrevious (t-1) K 0 u x e := by
  obtain ⟨eCan,eJoin,eWide,eWidth,eMap,eMode,uBit,zeroLe,eWord,tail,
    step,WBound,nBit,carry,emission⟩ := history
  exact ⟨⟨e,K,eCan,eJoin,eWide,eWidth,eMap,eMode,u,x,uBit,zeroLe,eWord,tail⟩,
    ⟨f,H,W,n,step,WBound,nBit,carry,emission⟩⟩

theorem actual_one_ten_seventeen_nine_eleven_incoming
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,9,11]) :
    IncomingFourFourHistory t L d := by
  have dWord := congrArg (List.take 4) word
  change wordPrefix (columnSum d L) 4=[1,10,17,9] at dWord
  have wide : 6≤L := by
    by_cases enough : 6≤L
    · exact enough
    · have eq : L=5 := by omega
      have third := congrArg (fun s : List Nat => s.getD 2 0) dWord
      change columnSum d L 2=17 at third
      rw [eq] at third
      have center := odd_center_input d 2
      change columnSum d 5 2=2*d 2 at center
      omega
  obtain ⟨e,K,eCan,eJoin,eWide,eWidth,eMap,eMode,u,x,uBit,zeroLe,eWord,tail⟩ :=
    actual_one_ten_high_growing_previous t L 0 9 d hL (by decide) can dWord
  obtain ⟨f,H,W,n,step,WBound,nBit,carry,emission⟩ :=
    actual_ten_eighteen_azero_predecessor (t-1) K 0 u x e (by omega)
      (by decide) uBit zeroLe eCan eWord
  have stepKeep := step
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_outWord,fWord,_fNo⟩ := step
  have fWord' : wordPrefix (columnSum f H) 4=[5,9,4+4*u,W] := by
    simpa only [Nat.add_zero] using fWord
  have eWord' : wordPrefix (columnSum e K) 4=[10,18,8+9*u,x] := by
    simpa only [Nat.add_zero] using eWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have fifthBound : columnSum f H 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have test : IncomingTest u W (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold IncomingTest
    dsimp only
    rw [← extend_four (columnSum f H) 5 9 (4+4*u) W fWord',fForward,eForward]
    have eThree := congrArg (List.take 3) eWord'
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] at eThree
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] ∧
      wordPrefix (columnSum d L) 5=[1,10,17,9,11]
    exact ⟨eThree,word⟩
  have selected := exact_incoming_four_four_sources ⟨u,uBit⟩ ⟨W,WBound⟩
    ⟨columnSum f H 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  exact ⟨e,K,u,x,f,H,W,n,
    ⟨eCan,eJoin,eWide,eWidth,eMap,eMode,uBit,zeroLe,eWord,tail,
      stepKeep,WBound,nBit,carry,emission⟩,
    by omega,by omega,selected,
    extend_four (columnSum f H) 5 9 (4+4*u) W fWord'⟩

def ExtendedFourFourAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H w g N,
    SameNongrowingFourStep t L d e K [12,7,4,4] [6,3,12,1] ∧
    SameNongrowingFourStep (t-1) K e f H [6,3,12,1] [3,1,16,w] ∧
    SameNongrowingFourStep ((t-1)-1) H f g N [3,1,16,w] [1,10,17,9] ∧
    wordPrefix (columnSum g N) 5=[1,10,17,9,11] ∧
    IncomingFourFourHistory (((t-1)-1)-1) N g

theorem actual_twelve_seven_four_four_extended_history
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) :
    columnSum d L 4=9 ∧ 10≤L ∧ FourFourAncestry t L d ∧
    ExtendedFourFourAncestry t L d := by
  have base := actual_twelve_seven_four_four_history t L d hL can word
  have wide := actual_twelve_seven_four_four_width_ten t L d hL can word
  obtain ⟨e,K,f,H,w,g,N,first,second,third,terminal⟩ := base.2
  have join1 := first.2.1
  have join2 := second.2.1
  have join3 := third.2.1
  have incoming := actual_one_ten_seventeen_nine_eleven_incoming
    (((t-1)-1)-1) N g (by omega) third.1 terminal
  exact ⟨base.1,wide,base.2,e,K,f,H,w,g,N,first,second,third,terminal,incoming⟩

#print axioms selected_incoming_preserves_accepted
#print axioms actual_one_ten_seventeen_nine_eleven_incoming
#print axioms actual_twelve_seven_four_four_extended_history
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncoming

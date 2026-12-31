import P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
import P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth

/-! SOURCE_ONLY_UNCOMPILED.
Refine the SAME accepted terminal18/fifth8 incoming tuple.
Original Native30 fields remain literal; accepted H59994 results are reused
on its existing f/J witness. No predecessor or inverse is reselected. -/
namespace P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAZero
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open Actual196TwoFourteenPZeroWidthBoundary
open P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_eighteen (a y v : Nat)
    (choices : IncomingFourthCases 18 a y v) : a=1 ∧ y=9 ∧ v=0 := by
  rcases choices with h|h|h|h|h|h|h|h|h <;>
    rcases h with ⟨hU,ha,hy,hv⟩ <;> omega

private theorem growing_fifth_selection (X n : Nat)
    (hX : X≤18) (_hn : n<2)
    (balance : 8+9+1=18+n+(X+1)%10) : n=0 ∧ X=9 := by
  omega

private theorem growing_upper_fifth (b : Nat) (_hb : b≤1)
    (reverse : (9+b)/10=0) : b=0 := by omega

private theorem nongrowing_fifth_selection (X b : Nat) (hb : b≤1)
    (reverse : (X+b)/10=0)
    (emission : 9=X%10+(X+b)%10) : X=4 ∧ b=1 := by omega

private theorem separated_fifth_carries (q : Nat → Nat) (K : Nat) (wide : 6≤K)
    (low1 : DecimalDigits.carry q 1=0)
    (low2 : DecimalDigits.carry q 2=0)
    (low3 : DecimalDigits.carry q 3=0)
    (low4 : DecimalDigits.carry q 4=0)
    (low5 : DecimalDigits.carry q 5=0)
    (high5 : DecimalDigits.carry q (K-5)=1) : 11≤K := by
  by_cases good : 11≤K
  · exact good
  have widths : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
  rcases widths with six | seven | eight | nine | ten
  · rw [show K-5=1 by omega,low1] at high5
    omega
  · rw [show K-5=2 by omega,low2] at high5
    omega
  · rw [show K-5=3 by omega,low3] at high5
    omega
  · rw [show K-5=4 by omega,low4] at high5
    omega
  · rw [show K-5=5 by omega,low5] at high5
    omega

def TerminalEighteenHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ∃ (e : Nat → Nat) (K x a n : Nat) (f : Nat → Nat) (J y v : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=W ∧ 6≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[10,18,18,x] ∧
    OverflowTail [10,18,18] (segment (columnSum e K) 1 3) 10 1 1 ∧
    AZeroTenPrevious (t-1) K 1 1 x e ∧
    SameNongrowingFourStep (t-1) K e f J [10,18,18,x] [5,9,9,y] ∧
    2≤t ∧ J=K ∧ a<2 ∧ n<2 ∧ y<10 ∧ v<2 ∧
    x+9=18+9*a ∧ x=2*y+v ∧ IncomingFourthCases 18 a y v ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=1 ∧
    DecimalDigits.carry (columnSum e K) 3=1 ∧
    DecimalDigits.carry (columnSum e K) 4=a ∧
    DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-3)=a ∧
    DecimalDigits.carry (columnSum e K) (K-4)=n ∧
    DecimalDigits.carry (columnSum f J) 1=0 ∧
    DecimalDigits.carry (columnSum f J) 2=0 ∧
    DecimalDigits.carry (columnSum f J) 3=0 ∧
    DecimalDigits.carry (columnSum f J) 4=0 ∧
    DecimalDigits.carry (columnSum f J) (J-1)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-2)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-3)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-4)=v ∧
    columnSum d W 4+9+a=18+n+(columnSum e K 4+a)%10 ∧
    a=1 ∧ n=0 ∧ x=18 ∧ y=9 ∧ v=0 ∧ 11≤K ∧
    wordPrefix (columnSum e K) 5=[10,18,18,18,9] ∧
    wordPrefix (columnSum f J) 5=[5,9,9,9,4] ∧
    DecimalDigits.carry (columnSum e K) 5=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum f J) 5=0 ∧
    DecimalDigits.carry (columnSum f J) (J-5)=1 ∧
    (P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming.IncomingHistory
       ((t-1)-1) J f ∧
     P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth.NongrowingIncomingHistory
       ((t-1)-1) J f)

theorem terminal_eighteen_preserves_incoming
    (t W : Nat) (d : Nat → Nat)
    (history : TerminalEighteenHistory t W d) :
    IncomingHistory t W 18 d := by
  obtain ⟨e,K,x,a,n,f,J,y,v,canE,join,room,width,map,mode,wordE,tail,
    previous,step,time,same,abit,nbit,small,vbit,linear,twice,choices,
    elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4,
    flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4,balance,
    _a,_n,_x,_y,_v,_wide,_ew,_fw,_el,_eh,_fl,_fh,_incoming⟩ := history
  exact ⟨e,K,x,a,n,f,J,y,v,canE,join,room,width,map,mode,wordE,tail,
    previous,step,time,same,abit,nbit,small,vbit,linear,twice,choices,
    elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4,
    flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4,balance⟩

theorem refine_supplied_terminal_eighteen
    (t W : Nat) (d : Nat → Nat)
    (history : IncomingHistory t W 18 d)
    (fifth : columnSum d W 4=8) :
    IncomingHistory t W 18 d ∧ 12≤W ∧ TerminalEighteenHistory t W d := by
  have keep := history
  obtain ⟨e,K,x,a,n,f,J,y,v,canE,join,room,width,map,mode,wordE,tail,
    previous,step,time,same,abit,nbit,small,vbit,linear,twice,choices,
    elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4,
    flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4,balance⟩ := history
  have keepStep := step
  obtain ⟨canF,fJoin,_fWidth,fMap,fMode,_currentWord,wordF,_relation⟩ := keepStep
  have eAd := canonical_admissible _ _ _ canE
  have fAd := canonical_admissible _ _ _ canF
  have roomJ : 6≤J := by omega
  obtain ⟨aOne,yNine,vZero⟩ := selected_eighteen a y v choices
  have xEighteen : x=18 := by omega
  have balanceNow := balance
  rw [fifth,aOne] at balanceNow
  obtain ⟨nZero,eFifth⟩ := growing_fifth_selection (columnSum e K 4) n
    (eAd.2.2.1 4 (by omega)) nbit balanceNow
  have eReverse := (folded_carry_transition (columnSum e K) K 4
    (by omega) eAd.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,ehi4,nZero,eFifth] at eReverse
  have eBit := DecimalDigits.carry_bounded (columnSum e K) K
    eAd.2.2.1 (K-5) (by omega)
  have eUpper5 := growing_upper_fifth (DecimalDigits.carry (columnSum e K) (K-5))
    eBit eReverse.symm
  have eLower5 : DecimalDigits.carry (columnSum e K) 5=1 := by
    change (columnSum e K 4+DecimalDigits.carry (columnSum e K) 4)/10=1
    rw [eFifth,elo4,aOne]
  have fOutput : nextColumns (columnSum f J) J 4=9 :=
    (fMap 4 (by omega)).trans eFifth
  have fReverse := (folded_carry_transition (columnSum f J) J 4
    (by omega) fAd.2.2.2.1).2
  rw [show J-1-4=J-5 by omega,fhi4,vZero] at fReverse
  have fEmission := folded_emission_no_overflow (columnSum f J) J 4
    (by omega) fAd.2.2.2.1 fMode
  rw [fOutput,flo4,show J-1-4=J-5 by omega,Nat.add_zero] at fEmission
  have fBit := DecimalDigits.carry_bounded (columnSum f J) J
    fAd.2.2.1 (J-5) (by omega)
  obtain ⟨fFifth,fUpper5⟩ := nongrowing_fifth_selection (columnSum f J 4)
    (DecimalDigits.carry (columnSum f J) (J-5)) fBit fReverse.symm fEmission
  have fLower5 : DecimalDigits.carry (columnSum f J) 5=0 := by
    change (columnSum f J 4+DecimalDigits.carry (columnSum f J) 4)/10=0
    rw [fFifth,flo4]
  have wideJ := separated_fifth_carries (columnSum f J) J roomJ
    flo1 flo2 flo3 flo4 fLower5 fUpper5
  have wideK : 11≤K := by omega
  have wideW : 12≤W := by omega
  have eFive : wordPrefix (columnSum e K) 5=[10,18,18,18,9] := by
    change wordPrefix (columnSum e K) 4 ++ [columnSum e K 4]=[10,18,18,18,9]
    rw [wordE,xEighteen,eFifth] <;> rfl
  have fFive : wordPrefix (columnSum f J) 5=[5,9,9,9,4] := by
    change wordPrefix (columnSum f J) 4 ++ [columnSum f J 4]=[5,9,9,9,4]
    rw [wordF,yNine,fFifth] <;> rfl
  have incoming :=
    P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming.actual_five_nine_nine_nine_four_incoming
      ((t-1)-1) J f (by omega) canF fFive
  have high :=
    P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth.refine_supplied_high_fifth_incoming
      ((t-1)-1) J f canF incoming fUpper5
  exact ⟨keep,wideW,e,K,x,a,n,f,J,y,v,canE,join,room,width,map,mode,wordE,tail,
    previous,step,time,same,abit,nbit,small,vbit,linear,twice,choices,
    elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4,
    flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4,balance,
    aOne,nZero,xEighteen,yNine,vZero,wideK,eFive,fFive,eLower5,eUpper5,fLower5,fUpper5,high⟩

theorem actual_terminal_eighteen_fifth_eight
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,10,18,18,8]) :
    IncomingHistory t W 18 d ∧ 12≤W ∧ TerminalEighteenHistory t W d := by
  have four := congrArg (fun s : List Nat => s.take 4) word
  change wordPrefix (columnSum d W) 4=[1,10,18,18] at four
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d W 4=8 at fifth
  have incoming := actual_one_ten_eighteen_incoming t W 18 d room
    (by unfold SelectedFourth; decide) can four
  exact refine_supplied_terminal_eighteen t W d incoming.1.2 fifth

#print axioms terminal_eighteen_preserves_incoming
#print axioms refine_supplied_terminal_eighteen
#print axioms actual_terminal_eighteen_fifth_eight
end P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight

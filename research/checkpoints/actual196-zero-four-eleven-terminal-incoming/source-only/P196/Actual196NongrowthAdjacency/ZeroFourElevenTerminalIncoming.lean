import P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
import P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths

/-! Attach the accepted terminal incoming result to the SAME three-row
R0 ancestry. Original witnesses, maps, widths, fifths and carries remain.
No inverse relation or accepted proof is reconstructed. -/
namespace P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZeroGrowing
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
open P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TerminalFifthHistory (s W m u : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H w g N v,
    SuppliedAZeroHistory (s+7) (W+3) W 0 0 0 1 u K H N w v d e f g ∧
    AZeroFourthPorts 0 0 0 1 K H N v e f g ∧
    columnSum e K 4=2+m+4*u ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=u ∧
    columnSum f H 4=1+2*u ∧
    DecimalDigits.carry (columnSum f H) 5=0 ∧
    DecimalDigits.carry (columnSum f H) (H-5)=m ∧
    columnSum g N 4=10+u ∧
    DecimalDigits.carry (columnSum g N) 5=1 ∧
    DecimalDigits.carry (columnSum g N) (N-5)=0 ∧
    w=2 ∧ v=10 ∧ 10≤W ∧
    (OneTenHighGrowingPrevious ((s-1)-1-1) N 0 10 g ∧
      IncomingHistory ((s-1)-1-1) N u g)

theorem terminal_fifths_preserve_fifth_history
    (s W m u : Nat) (d : Nat → Nat)
    (history : TerminalFifthHistory s W m u d) :
    FifthHistory s W m u d := by
  obtain ⟨e,K,f,H,w,g,N,v,parent,ports,eFifth,eLower,eUpper,
    fFifth,fLower,fUpper,gFifth,gLower,gUpper,wEq,vEq,wide,_terminal⟩ := history
  exact ⟨e,K,f,H,w,g,N,v,parent,ports,eFifth,eLower,eUpper,
    fFifth,fLower,fUpper,gFifth,gLower,gUpper,wEq,vEq,wide⟩

theorem refine_supplied_zero_four_eleven_terminal
    (s W m u : Nat) (d : Nat → Nat)
    (history : FifthHistory s W m u d) :
    FifthHistory s W m u d ∧ TerminalFifthHistory s W m u d := by
  refine ⟨history,?_⟩
  obtain ⟨e,K,f,H,w,g,N,v,parent,ports,eFifth,eLower,eUpper,
    fFifth,fLower,fUpper,gFifth,gLower,gUpper,wEq,vEq,wide⟩ := history
  have keepParent := parent
  obtain ⟨packed,step1,step2,step3⟩ := keepParent
  obtain ⟨_can,_join,_width,_z,_r,sourcePorts,_low,_word⟩ := packed
  have hu : u<2 := sourcePorts.2.2.2.1
  have kJoin : K=W := step1.2.1
  have hJoin : H=K := step2.2.1
  obtain ⟨gCan,gJoin,_gWidth,_gMap,_gMode,_fWord,gWord,_gNo⟩ := step3
  change wordPrefix (columnSum g N) 4=[1,10,17,v] at gWord
  have four : wordPrefix (columnSum g N) 4=[1,10,17,10] := by
    simpa only [vEq] using gWord
  have five : wordPrefix (columnSum g N) 5=[1,10,17,10,10+u] := by
    change wordPrefix (columnSum g N) 4 ++ [columnSum g N 4]=[1,10,17,10,10+u]
    rw [four,gFifth]
  have terminalCan : Canonical (orbit 196 ((s-1)-1-1)) g N := by
    simpa only [Nat.add_sub_cancel] using gCan
  have terminal := actual_one_ten_seventeen_ten_incoming ((s-1)-1-1) N u g
    (by omega) hu terminalCan five
  exact ⟨e,K,f,H,w,g,N,v,parent,ports,eFifth,eLower,eUpper,
    fFifth,fLower,fUpper,gFifth,gLower,gUpper,wEq,vEq,wide,terminal⟩

#print axioms terminal_fifths_preserve_fifth_history
#print axioms refine_supplied_zero_four_eleven_terminal
end P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming

import P196.Actual196TwoFourteenPZeroAZero
import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar

/-! SOURCE_ONLY_UNCOMPILED. Refine the original accepted e45cc558 ancestry.
No inverse source or actual predecessor is reconstructed. The original supplied
e/K, f/H/w, g/N/v tuple and all three complete SameNongrowingFourStep bodies
are retained. The duplicate draft d9561276 is deliberately not imported. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroAZero
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def SuppliedAZeroHistory
    (t L J7 z r b c n7 K H N w v : Nat) (e7 e f g : Nat → Nat) : Prop :=
  PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
  SameNongrowingFourStep (t-7) J7 e7 e K
    [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
    [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
  SameNongrowingFourStep ((t-7)-1) K e f H
    [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2]
    [3,1,16+2*b,w] ∧
  SameNongrowingFourStep (((t-7)-1)-1) H f g N
    [3,1,16+2*b,w] [1,10,17+b,v]

def AZeroFourthPorts
    (z r b c K H N v : Nat) (e f g : Nat → Nat) : Prop :=
  0<z+r+b+c ∧ v=terminalFourth z r b c ∧
    DecimalDigits.carry (columnSum g N) (N-4)=terminalCut z r b c ∧
    DecimalDigits.carry (columnSum f H) (H-4)=middleCut z r b c ∧
    DecimalDigits.carry (columnSum e K) (K-4)=firstCut z r b c

def AZeroFourthHistory
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  ∃ e K f H w g N v,
    SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g ∧
    AZeroFourthPorts z r b c K H N v e f g

theorem refine_supplied_azero_fourth
    (t L J7 z r b c n7 K H N w v : Nat) (e7 e f g : Nat → Nat)
    (parent : SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g) :
    SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g ∧
      AZeroFourthPorts z r b c K H N v e f g := by
  have original := parent
  obtain ⟨source,first,second,third⟩ := parent
  obtain ⟨_e7Can,_totalJoin,wide,zBit,rBit,ports,_low,_word⟩ := source
  have bBit : b<2 := ports.2.1
  have cBit : c<2 := ports.2.2.1
  obtain ⟨eCan,eJoin,_eWidth,eMap,_eMode,currentWord,eWord,_eNo⟩ := first
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_eWord,fWord,_fNo⟩ := second
  obtain ⟨gCan,gJoin,_gWidth,gMap,_gMode,_fWord,gWord,_gNo⟩ := third
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have gAd := canonical_admissible _ _ _ gCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 4 eAd (by omega)).trans
    (Actual196FourteenSourceEighteenZeroReturn.image_four
      (columnSum e K) K J7 e7 (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 4 fAd (by omega)).trans
    (Actual196FourteenSourceEighteenZeroReturn.image_four
      (columnSum f H) H K e (by omega) fMap)
  have gForward := (actual_forwardPrefix (columnSum g N) N 4 gAd (by omega)).trans
    (Actual196FourteenSourceEighteenZeroReturn.image_four
      (columnSum g N) N H f (by omega) gMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-4)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-4) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-4)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-4) (by omega)
    omega
  have gBit : DecimalDigits.carry (columnSum g N) (N-4)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum g N) N gAd.2.2.1
      (N-4) (by omega)
    omega
  have vBound : v<19 := by
    have value := congrArg (fun s : List Nat => s.getD 3 0) gWord
    change columnSum g N 3=v at value
    have bound := gAd.2.2.1 3 (by omega)
    omega
  have test : ThreeStepTest z r b c v
      (DecimalDigits.carry (columnSum g N) (N-4))
      (DecimalDigits.carry (columnSum f H) (H-4))
      (DecimalDigits.carry (columnSum e K) (K-4)) := by
    unfold ThreeStepTest
    dsimp only
    rw [← gWord,gForward,fForward,eForward]
    have firstThree := congrArg (List.take 3) fWord
    change wordPrefix (columnSum f H) 3=[3,1,16+2*b] at firstThree
    change wordPrefix (columnSum f H) 3=[3,1,16+2*b] ∧
      wordPrefix (columnSum e K) 4=
        [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
      wordPrefix (columnSum e7 J7) 4=
        [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
    exact ⟨firstThree,eWord,currentWord⟩
  have selected := three_step_fourth_classifier
    ⟨z,zBit⟩ ⟨r,rBit⟩ ⟨b,bBit⟩ ⟨c,cBit⟩ ⟨v,vBound⟩
    ⟨DecimalDigits.carry (columnSum g N) (N-4),gBit⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-4),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-4),eBit⟩ test
  exact ⟨original,selected⟩

theorem pzero_azero_fourth_history
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
      AZeroFourthHistory t L J7 z r b c n7 e7 := by
  obtain ⟨keep,e,K,first,f,H,w,g,N,v,second,third⟩ :=
    Actual196TwoFourteenPZeroAZero.pzero_azero_three_predecessors
      t L J7 z r b c n7 e7 source
  have supplied : SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g :=
    ⟨keep,first,second,third⟩
  exact ⟨source,e,K,f,H,w,g,N,v,
    refine_supplied_azero_fourth t L J7 z r b c n7 K H N w v e7 e f g supplied⟩

theorem azero_fourth_history_preserves_accepted
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : AZeroFourthHistory t L J7 z r b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
    ∃ e K,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
      AZeroTwoPrevious ((t-7)-1) K z b (10*b+(1+3*z+2*r+9*c)/2) e := by
  obtain ⟨e,K,f,H,w,g,N,v,parent,_cuts⟩ := history
  obtain ⟨source,first,second,third⟩ := parent
  exact ⟨source,e,K,first,f,H,w,g,N,v,second,third⟩

theorem azero_fourth_history_terminal
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : AZeroFourthHistory t L J7 z r b c n7 e7) :
    ∃ g N, Canonical (orbit 196 (t-10)) g N ∧
      N=J7 ∧ N+3=L ∧ 5≤N ∧ 0<z+r+b+c ∧
      wordPrefix (columnSum g N) 4=[1,10,17+b,terminalFourth z r b c] ∧
      DecimalDigits.carry (columnSum g N) (N-4)=terminalCut z r b c := by
  obtain ⟨e,K,f,H,w,g,N,v,parent,cuts⟩ := history
  obtain ⟨source,first,second,third⟩ := parent
  obtain ⟨_e7Can,totalJoin,wide,_zBit,_rBit,_ports,_low,_word⟩ := source
  have eJoin := first.2.1
  have fJoin := second.2.1
  obtain ⟨gCan,gJoin,_gWidth,_gMap,_gMode,_fWord,gWord,_gNo⟩ := third
  obtain ⟨positive,value,gCut,_fCut,_eCut⟩ := cuts
  have time : (((t-7)-1)-1)-1=t-10 := by omega
  refine ⟨g,N,?_,by omega,by omega,by omega,positive,?_,gCut⟩
  · simpa only [time] using gCan
  · simpa only [value] using gWord

theorem supplied_azero_width_six
    (t L J7 z r b c n7 K H N w v : Nat) (e7 e f g : Nat → Nat)
    (parent : SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g) :
    6≤J7 := by
  obtain ⟨source,first,second,third⟩ := parent
  obtain ⟨_e7Can,_totalJoin,wide,_zBit,_rBit,_ports,_low,e7Word⟩ := source
  have eJoin := first.2.1
  have fJoin := second.2.1
  have gJoin := third.2.1
  have gWord := third.2.2.2.2.2.2.1
  by_cases enough : 6≤J7
  · exact enough
  · have currentWidth : J7=5 := by omega
    have terminalWidth : N=5 := by omega
    have currentThird := congrArg (fun s : List Nat => s.getD 2 0) e7Word
    have terminalThird := congrArg (fun s : List Nat => s.getD 2 0) gWord
    change columnSum e7 J7 2=4+2*z+9*b at currentThird
    change columnSum g N 2=17+b at terminalThird
    rw [currentWidth] at currentThird
    rw [terminalWidth] at terminalThird
    have currentCenter := odd_center_input e7 2
    have terminalCenter := odd_center_input g 2
    change columnSum e7 5 2=2*e7 2 at currentCenter
    change columnSum g 5 2=2*g 2 at terminalCenter
    omega

theorem pzero_azero_width_six
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    6≤J7 := by
  obtain ⟨keep,e,K,first,f,H,w,g,N,v,second,third⟩ :=
    Actual196TwoFourteenPZeroAZero.pzero_azero_three_predecessors
      t L J7 z r b c n7 e7 source
  exact supplied_azero_width_six t L J7 z r b c n7 K H N w v e7 e f g
    ⟨keep,first,second,third⟩

#print axioms refine_supplied_azero_fourth
#print axioms pzero_azero_fourth_history
#print axioms azero_fourth_history_preserves_accepted
#print axioms azero_fourth_history_terminal
#print axioms supplied_azero_width_six
#print axioms pzero_azero_width_six
end P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory

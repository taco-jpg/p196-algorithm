import P196.Actual196NongrowthAdjacency.FiveSevenGrowingOneHighZeroFifths
import P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight

/-! SOURCE_ONLY_UNCOMPILED.
Attach accepted Native40 to the SAME g/N retained by Native38.
Every c=0 field remains; only c=1 receives the terminal18 history.
The auxiliary L=J7+3 is not confused with the current growing width. -/
namespace P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196FourteenSourceEighteenNongrowingReturn (EarlierFourteen)
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingFifths

open P196.Actual196NongrowthAdjacency.FiveSevenGrowingOneHighZeroFifths
open P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight
set_option autoImplicit false
set_option Elab.async false

theorem refine_supplied_terminal_ports
    (t K H N c m u : Nat) (e f g : Nat → Nat)
    (ports : OneHighZeroFifthPorts t K H N c m u e f g)
    (one : c=1) :
    OneHighZeroFifthPorts t K H N c m u e f g ∧
      12≤N ∧ TerminalEighteenHistory ((((t-7)-1)-1)-1) N g := by
  have keep := ports
  obtain ⟨_cm,_mu,_eFifth,_fFifth,gFifth,_el,_eh,_fl,_fh,_gl,_gh,incoming⟩ := ports
  have current :
      P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming.IncomingHistory
        ((((t-7)-1)-1)-1) N 18 g := by
    simpa only [one] using incoming.1.2
  have fifth : columnSum g N 4=8 := by
    simpa only [one] using gFifth
  have refined := refine_supplied_terminal_eighteen
    ((((t-7)-1)-1)-1) N g current fifth
  exact ⟨keep,refined.2⟩

def TerminalFifthHistory
    (t L J7 c m u : Nat) (e7 : Nat → Nat) : Prop :=
  ∃ e K f H w g N v,
    OneHighZeroSupplied t L J7 c u K H N w v e7 e f g ∧
      OneHighZeroFifthPorts t K H N c m u e f g ∧
      (c=1 → 12≤N ∧ TerminalEighteenHistory ((((t-7)-1)-1)-1) N g)

theorem terminal_history_preserves_fifth_history
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : TerminalFifthHistory t L J7 c m u e7) :
    OneHighZeroFifthHistory t L J7 c m u e7 := by
  obtain ⟨e,K,f,H,w,g,N,v,supplied,ports,_terminal⟩ := history
  exact ⟨e,K,f,H,w,g,N,v,supplied,ports⟩

theorem refine_supplied_terminal_history
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : OneHighZeroFifthHistory t L J7 c m u e7) :
    OneHighZeroFifthHistory t L J7 c m u e7 ∧
      TerminalFifthHistory t L J7 c m u e7 := by
  refine ⟨history,?_⟩
  obtain ⟨e,K,f,H,w,g,N,v,supplied,ports⟩ := history
  refine ⟨e,K,f,H,w,g,N,v,supplied,ports,?_⟩
  intro one
  exact (refine_supplied_terminal_ports t K H N c m u e f g ports one).2

theorem terminal_history_original_width
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : TerminalFifthHistory t L J7 c m u e7)
    (one : c=1) : 12≤J7 ∧ 15≤L := by
  obtain ⟨e,K,f,H,w,g,N,v,supplied,_ports,terminal⟩ := history
  obtain ⟨parent,_cuts⟩ := supplied
  obtain ⟨source,step1,step2,step3⟩ := parent
  have originalJoin : J7+3=L := source.2.1
  have kJoin : K=J7 := step1.2.1
  have hJoin : H=K := step2.2.1
  have nJoin : N=H := step3.2.1
  have wide : 12≤N := (terminal one).1
  constructor <;> omega

def TerminalGrowingHistory
    (t L p z r m : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ a b c n, FiveTwelveGrowingPorts (columnSum e K) K a b c n ∧
        ThreeTenPlusGrowingCases (columnSum e K) p z r a b c n ∧
        ∃ v, v<2 ∧ v=DecimalDigits.carry (columnSum e K) (K-5) ∧
          GrowingFifthCases (columnSum e K) K p z r m a b c n v ∧
          (p=1 → z=1) ∧ (p=1 → EarlierFourteen (t-1) K) ∧
          columnSum d L 4=SecondFifth p r m ∧
          DecimalDigits.carry (columnSum d L) (L-5)=SecondUpperFive z m ∧
          (p=0 → a=0 → z=1 → b=1 → r=0 →
            AZeroFourthHistory ((t-1)+7) (K+3) K 1 0 1 c n e ∧
              TerminalFifthHistory ((t-1)+7) (K+3) K c m n e)

theorem terminal_growing_preserves_history
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : TerminalGrowingHistory t L p z r m d) :
    OneHighZeroGrowingHistory t L p z r m d := by
  obtain ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,route⟩ := history
  refine ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,?_⟩
  intro pZero aZero zOne bOne rZero
  have old := route pZero aZero zOne bOne rZero
  exact ⟨old.1,terminal_history_preserves_fifth_history
    ((t-1)+7) (K+3) K c m u e old.2⟩

theorem refine_supplied_terminal_growing
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : OneHighZeroGrowingHistory t L p z r m d) :
    OneHighZeroGrowingHistory t L p z r m d ∧
      TerminalGrowingHistory t L p z r m d := by
  refine ⟨history,?_⟩
  obtain ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,route⟩ := history
  refine ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,?_⟩
  intro pZero aZero zOne bOne rZero
  have old := route pZero aZero zOne bOne rZero
  exact ⟨old.1,(refine_supplied_terminal_history
    ((t-1)+7) (K+3) K c m u e old.2).2⟩

#print axioms refine_supplied_terminal_ports
#print axioms terminal_history_preserves_fifth_history
#print axioms refine_supplied_terminal_history
#print axioms terminal_history_original_width
#print axioms terminal_growing_preserves_history
#print axioms refine_supplied_terminal_growing
end P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen

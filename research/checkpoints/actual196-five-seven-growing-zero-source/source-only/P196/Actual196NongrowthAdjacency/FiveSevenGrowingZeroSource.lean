import P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingFifths
import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion

/-! SOURCE_ONLY_UNCOMPILED.
SAME p0/a0/z0 source restriction. Existing fourth-history and actual FourFour
theorems are reused. The PZeroActualSource index adapter uses (s+7)-7=s;
all actual source rows and times are unchanged. -/
namespace P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenNongrowingReturn (EarlierFourteen)
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingFifths
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ZeroSourceRoute
    (s K r m b c u v : Nat) (e : Nat → Nat) : Prop :=
  AZeroFourthHistory (s+7) (K+3) K 0 r b c u e ∧
    0<r+b+c ∧
    (b=0 →
      (r=0 ∧ c=1) ∨
      (r=1 ∧ c=0 ∧ m=1 ∧ u=0 ∧ v=0 ∧
        columnSum e K 4=9 ∧ 10≤K ∧ FourFourAncestry s K e))

private theorem supplied_zero_source_route
    (s K r m b c u v : Nat) (e : Nat → Nat)
    (hK : 5≤K) (hr : r<2) (hm : m<2)
    (can : Canonical (orbit 196 s) e K)
    (ports : FiveTwelveGrowingPorts (columnSum e K) K 0 b c u)
    (lower4 : DecimalDigits.carry (columnSum e K) 4=c)
    (word : wordPrefix (columnSum e K) 5=
      [12,7,4+9*b,2+2*r+9*c,4+3*r+2*m+9*u])
    (corner : r=1 → m=1 → u=0 → c=0 ∧ v=0) :
    ZeroSourceRoute s K r m b c u v e := by
  have word4 := congrArg (List.take 4) word
  change wordPrefix (columnSum e K) 4=[12,7,4+9*b,2+2*r+9*c] at word4
  have fifth := congrArg (fun q : List Nat => q.getD 4 0) word
  change columnSum e K 4=4+3*r+2*m+9*u at fifth
  have packed : PZeroActualSource (s+7) (K+3) K 0 r 0 b c u e := by
    refine ⟨?_,rfl,hK,by decide,hr,ports,lower4,?_⟩
    · simpa only [Nat.add_sub_cancel] using can
    · simpa only [Nat.mul_zero,Nat.add_zero] using word4
  have old := (pzero_azero_fourth_history (s+7) (K+3) K 0 r b c u e packed).2
  obtain ⟨g,N,_can,_join,_outer,_wide,positive,_word,_cut⟩ :=
    azero_fourth_history_terminal (s+7) (K+3) K 0 r b c u e old
  have positive' : 0<r+b+c := by simpa only [Nat.zero_add] using positive
  refine ⟨old,positive',?_⟩
  intro bZero
  subst b
  have cBit : c<2 := ports.2.2.1
  have uBit : u<2 := ports.2.2.2.1
  by_cases rZero : r=0
  · exact Or.inl ⟨rZero,by omega⟩
  · have rOne : r=1 := by omega
    have cZero : c=0 := by
      apply Classical.byContradiction
      intro bad
      have cOne : c=1 := by omega
      have impossibleWord : wordPrefix (columnSum e K) 4=[12,7,4,13] := by
        simpa only [rOne,cOne,Nat.mul_zero,Nat.add_zero] using word4
      exact actual_twelve_seven_four_thirteen_impossible
        s K e (by omega) can impossibleWord
    have fourFour : wordPrefix (columnSum e K) 4=[12,7,4,4] := by
      simpa only [rOne,cZero,Nat.mul_zero,Nat.add_zero] using word4
    have checked := actual_twelve_seven_four_four_history s K e (by omega) can fourFour
    have wide := actual_twelve_seven_four_four_width_ten s K e (by omega) can fourFour
    have fifth' : columnSum e K 4=7+2*m+9*u := by simpa only [rOne] using fifth
    have exactFifth := checked.1
    have mOne : m=1 := by omega
    have uZero : u=0 := by omega
    have selected := corner rOne mOne uZero
    exact Or.inr ⟨rOne,cZero,mOne,uZero,selected.2,checked.1,wide,checked.2⟩

def ZeroSourceGrowingHistory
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
          (p=0 → a=0 → z=0 → ZeroSourceRoute (t-1) K r m b c n v e)

theorem zero_source_history_preserves_growing_history
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : ZeroSourceGrowingHistory t L p z r m d) :
    GrowingFifthHistory t L p z r m d := by
  obtain ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,_new⟩ := history
  exact ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5⟩

theorem refine_supplied_zero_source
    (t L p z r m : Nat) (d : Nat → Nat) (hm : m<2)
    (history : GrowingFifthHistory t L p z r m d) :
    GrowingFifthHistory t L p z r m d ∧ ZeroSourceGrowingHistory t L p z r m d := by
  refine ⟨history,?_⟩
  obtain ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5⟩ := history
  have route : p=0 → a=0 → z=0 → ZeroSourceRoute (t-1) K r m b c u v e := by
    intro pZero aZero zZero
    subst p
    subst a
    subst z
    have lower4 : DecimalDigits.carry (columnSum e K) 4=c := by
      rcases choices with small | bad | bad | bad
      · exact small.2.2
      · have contradiction := bad.1
        omega
      · have contradiction := bad.1
        omega
      · have contradiction := bad.1
        omega
    rcases fifthCases with small | bad | bad
    · obtain ⟨_pZero,source,_low5,corner⟩ := small
      have source' : wordPrefix (columnSum e K) 5=
          [12,7,4+9*b,2+2*r+9*c,4+3*r+2*m+9*u] := by
        simpa only [SmallFifthOffset,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using source
      exact supplied_zero_source_route (t-1) K r m b c u v e hK hr hm can
        ports lower4 source' (corner rfl)
    · have contradiction := bad.1
      omega
    · have contradiction := bad.1
      omega
  exact ⟨word,hL,hp,hz,hr,e,K,can,join,hK,width,map,mode,a,b,c,u,ports,choices,
    v,vBit,vEq,fifthCases,selected,back,fifth,upper5,route⟩

#print axioms zero_source_history_preserves_growing_history
#print axioms refine_supplied_zero_source
end P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource

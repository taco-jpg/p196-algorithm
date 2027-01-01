import P196.CapActualNineTenNineNineFourNineTenPredecessorHistory
import P196.Actual196OneOneVZeroSeventhNineHistory

/-! Preserve the complete prior OneOne history and its SAME two growing witnesses.
Only the selected [9,10,9,9,4,9,10] word receives the finite predecessor
restriction. All nineteen unresolved predecessor rows and every other Nine
word remain. No new original assumption or whole-family exclusion is added. -/
namespace CapActualOneOneSelectedNinePredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory
open Actual196OneOneVZeroSeventhNineHistory
open CapActualNineTenNineNineFourNineTenPredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneOneSelectedNinePredecessorHistory
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  OneOneVZeroSeventhNineHistory t L H d ∧
  ∃ e K D, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (D=4 ∨ D=14) ∧ wordPrefix (columnSum e K) 5=[10,0,0,9,D] ∧
    OverflowTail [1,0,10,4] (segment (columnSum e K) 1 4) 10 1 1 ∧
    5≤K ∧ D=14 ∧ TenZeroZeroNineActualHistory (t-1) K D e ∧
    ∃ p s, p<2 ∧ s<2 ∧ 6≤K ∧
      wordPrefix (columnSum e K) 6=[10,0,0,9,14,5+9*p] ∧
      OverflowTail [1,0,10,4,10] (segment (columnSum e K) 1 5) 10 1 1 ∧
      SevenColumn.carry (5+9*p) 1=p ∧ SevenColumn.carry (5+9*p) s=p ∧
      TenZeroZeroNineSixthHistory (t-1) K p e
    ∧ ∃ f J E, Canonical (orbit 196 ((t-1)-1)) f J ∧
    (t-1)-1<(t-1) ∧ 5≤J ∧ J+1=K ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧
    (E=4 ∨ E=14) ∧ wordPrefix (columnSum f J) 5=[9,10,9,9,E] ∧
    OverflowTail [0,0,9,14] (segment (columnSum f J) 1 4) 9 0 1 ∧
    E=4 ∧ 7≤J ∧
    ∃ U r z, U<19 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum f J) 6=[9,10,9,9,4,U] ∧
      OverflowTail [0,0,9,14,5+9*p] (segment (columnSum f J) 1 5) 9 0 1 ∧
      SevenColumn.carry U z=r ∧
      ((p=0 ∧ U=1+9*r ∧ SevenColumn.carry U 0=r) ∨
       (p=1 ∧ U=9 ∧ r=1 ∧ z=1 ∧ SevenColumn.carry U 0=0))
      ∧ wordPrefix (columnSum f J) 7 ∈ NineSeventhRows H
      ∧ (wordPrefix (columnSum f J) 7=[9,10,9,9,4,9,10] →
        NineTenNineNineFourNineTenPredecessorHistory ((t-1)-1) J f)

theorem refine_one_one_selected_nine_predecessor
    (t L H : Nat) (d : Nat → Nat)
    (old : OneOneVZeroSeventhNineHistory t L H d) :
    OneOneSelectedNinePredecessorHistory t L H d := by
  obtain ⟨e,K,D,he,heAge,hKL,heWidth,heMap,heMode,hD,he5,heTail,
    hKold,hD14,hTen,p,s,hpbit,hs,hK6,he6,heTail6,hLower,hReverse,
    hTenSixth,f,J,E,hf,hfAge,hJold,hJK,hfWidth,hfMap,hfMode,hE,
    hf5,hfTail,hE4,hJ7,U,r,z,hU,hr,hz,hf6,hfTail6,
    hFinal,hCases,hselected⟩ := old.2.2.2
  have hnew : wordPrefix (columnSum f J) 7=[9,10,9,9,4,9,10] →
      NineTenNineNineFourNineTenPredecessorHistory ((t-1)-1) J f := by
    intro hprefix
    exact actual_nine_ten_nine_nine_four_nine_ten_predecessor
      ((t-1)-1) J f hJ7 hf hprefix
  exact ⟨old,e,K,D,he,heAge,hKL,heWidth,heMap,heMode,hD,he5,heTail,
    hKold,hD14,hTen,p,s,hpbit,hs,hK6,he6,heTail6,hLower,hReverse,
    hTenSixth,f,J,E,hf,hfAge,hJold,hJK,hfWidth,hfMap,hfMode,hE,
    hf5,hfTail,hE4,hJ7,U,r,z,hU,hr,hz,hf6,hfTail6,
    hFinal,hCases,hselected,hnew⟩

end CapActualOneOneSelectedNinePredecessorHistory

#print axioms CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor

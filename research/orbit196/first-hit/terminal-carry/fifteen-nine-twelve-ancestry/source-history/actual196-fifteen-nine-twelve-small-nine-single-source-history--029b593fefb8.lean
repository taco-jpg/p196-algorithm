import P196.Actual196ThreeFlatSmallNineSingleSourceHistory
import P196.CapActualFifteenNineTwelveSelectedNinePredecessorHistory

/-! Preserve both complete Cap original records and all literal old witness
fields. The c=0 callback alone receives the SmallNine refinement on the same
f/J, then the actual wrapper uses the same e/K and exact T-10 parameter.
The c=1 arm, the conditional 50-of-69 history, and all other rows remain. -/
namespace Actual196FifteenNineTwelveSmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroSeventhHistory
open Actual196ThreeFlatVZeroSeventhHistory
open Actual196FifteenNineTwelveCZeroVZeroSeventhHistory
open Actual196ThreeFlatVZeroSeventhNineHistory
open Actual196FifteenNineTwelveCZeroVZeroNineHistory
open CapActualThreeFlatSelectedNinePredecessorHistory
open CapActualFifteenNineTwelveSelectedNinePredecessorHistory
open Actual196ThreeFlatSmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def CZeroSmallNineAncestorHistory
    (t L Z : Nat) (d : Nat → Nat) : Prop :=
  CZeroSelectedNinePredecessorAncestorHistory t L Z d ∧
  ∃ e K f J a b c u v r,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 7≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 6=[7,14,15,12,4,9] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ a=1 ∧
    c<2 ∧ u<2 ∧ v<2 ∧ r<2 ∧ b≤c ∧ u≤c ∧ u≤v ∧ r≤v ∧
    wordPrefix (columnSum f J) 6=[16,16,8+9*b,4+9*c,9*u,9+9*v] ∧
    SevenColumn.carry (9+9*v) r=v
    ∧ (b=1 → u=v)
    ∧ (c=0 → SixteenSixteenEightFourZeroHistory ((t-1)-1) J f)
    ∧ (c=0 → ThreeFlatBoundaryHistory ((t-1)-1) J f)
    ∧ (c=0 → ThreeFlatSixthHistory ((t-1)-1) J v f)
    ∧ (c=0 → v=0)
    ∧ (c=0 →
      wordPrefix (columnSum f J) 7=[16,16,8,4,0,9,1+Z/2] ∧
      ThreeFlatVZeroSeventhHistory ((t-1)-1) J (1+Z/2) f)
    ∧ (c=0 → ThreeFlatVZeroSeventhNineHistory ((t-1)-1) J (1+Z/2) f)
    ∧ (c=0 → ThreeFlatSelectedNinePredecessorHistory ((t-1)-1) J (1+Z/2) f)
    ∧ (c=0 → ThreeFlatSmallNineHistory ((t-1)-1) J (1+Z/2) f)

theorem refine_c_zero_small_nine_ancestor
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSelectedNinePredecessorAncestorHistory t L Z d) :
    CZeroSmallNineAncestorHistory t L Z d := by
  have hprevious := old
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,
    hK7,hf,hJK,hJ6,heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,
    hb,hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,
    hrv,hp6,hterminal,heq,hprior,hboundary,hthree,hvzero,hseventh,
    hnew,hCapSelected⟩ := hprevious.2
  have hsmall : c=0 →
      ThreeFlatSmallNineHistory ((t-1)-1) J (1+Z/2) f := by
    intro hc0
    exact refine_three_flat_small_nine_history
      ((t-1)-1) J (1+Z/2) f (hCapSelected hc0)
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,
    hK7,hf,hJK,hJ6,heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,
    hb,hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,
    hrv,hp6,hterminal,heq,hprior,hboundary,hthree,hvzero,hseventh,
    hnew,hCapSelected,hsmall⟩

def CZeroSmallNineActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  CZeroSelectedNinePredecessorActualHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    CZeroThreeFlatAncestorHistory (t-1) K e ∧ t-1<t ∧
    CZeroBoundaryAncestorHistory (t-1) K e
    ∧ CZeroSixthAncestorHistory (t-1) K e
    ∧ CZeroSeventhAncestorHistory (t-1) K (T-10) e
    ∧ CZeroVZeroSeventhAncestorHistory (t-1) K (T-10) e
    ∧ CZeroVZeroNineAncestorHistory (t-1) K (T-10) e
    ∧ CZeroSelectedNinePredecessorAncestorHistory (t-1) K (T-10) e
    ∧ CZeroSmallNineAncestorHistory (t-1) K (T-10) e

theorem refine_c_zero_small_nine_actual
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSelectedNinePredecessorActualHistory t L T d) :
    CZeroSmallNineActualHistory t L T d := by
  have hprevious := old
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh,hvzero,hnew,hCapSelected⟩ := hprevious.2
  have hsmall := refine_c_zero_small_nine_ancestor
    (t-1) K (T-10) e hCapSelected
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh,hvzero,hnew,hCapSelected,hsmall⟩

end Actual196FifteenNineTwelveSmallNineSingleSourceHistory

#print axioms Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_ancestor
#print axioms Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_actual

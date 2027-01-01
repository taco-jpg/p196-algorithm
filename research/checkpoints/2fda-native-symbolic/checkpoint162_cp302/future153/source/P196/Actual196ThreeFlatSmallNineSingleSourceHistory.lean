import P196.Actual196OneOneSmallNineSingleSourceHistory
import P196.CapActualThreeFlatSelectedNinePredecessorHistory

/-! Preserve both complete Cap boundary and three-flat records, their literal
old tuples, and the conditional 50-of-69 restriction. The new refinement is
applied only to the already retained same actual e/K and g/I witnesses. -/
namespace Actual196ThreeFlatSmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open CapActualOneOneZeroTenFourTenSixthHistory
open CapActualTwoTwoOneZeroTenOneOneSixthHistory
open Actual196ThreeFlatVZeroSeventhHistory
open Actual196OneOneVZeroSeventhNineHistory
open Actual196ThreeFlatVZeroSeventhNineHistory
open CapActualOneOneSelectedNinePredecessorHistory
open CapActualThreeFlatSelectedNinePredecessorHistory
open Actual196OneOneSmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BoundarySmallNineHistory
    (t L S : Nat) (d : Nat → Nat) : Prop :=
  BoundarySelectedNinePredecessorHistory t L S d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 5=[1,1,0,10,4] ∧
      OneOneZeroTenFourHistory (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      ∃ a D, a<2 ∧ (D=0 ∨ D=10) ∧
        wordPrefix (columnSum e K) 5=[11,9*a,10,9,D] ∧
        OverflowTail [2,1,0,10] (segment (columnSum e K) 1 4) 11 1 1))
    ∧ (wordPrefix (columnSum e K) 6=[1,1,0,10,4,10] ∨
      (0=1 ∧ wordPrefix (columnSum e K) 6=[11,9,10,9,0,10]))
    ∧ (DecimalDigits.carry (columnSum e K) K=0 →
      OneOneZeroTenFourTenSixthHistory (t-1) K e)
    ∧ DecimalDigits.carry (columnSum e K) K=0 ∧ K=L
    ∧ wordPrefix (columnSum e K) 7=[1,1,0,10,4,10,S-7]
    ∧ OneOneVZeroSeventhNineHistory (t-1) K (S-7) e
    ∧ OneOneSelectedNinePredecessorHistory (t-1) K (S-7) e
    ∧ OneOneSmallNineHistory (t-1) K (S-7) e

theorem refine_boundary_small_nine_history
    (t L S : Nat) (d : Nat → Nat)
    (old : BoundarySelectedNinePredecessorHistory t L S d) :
    BoundarySmallNineHistory t L S d := by
  have hprevious := old
  obtain ⟨e,K,he,hage,hw,hmap,hcases,hselected,hOne,hNGmode,hNGwidth,he7,
    hnew,hCapSelected⟩ := hprevious.2
  have hsmall := refine_one_one_small_nine_history
    (t-1) K (S-7) e hCapSelected
  exact ⟨old,e,K,he,hage,hw,hmap,hcases,hselected,hOne,hNGmode,hNGwidth,he7,
    hnew,hCapSelected,hsmall⟩

def ThreeFlatSmallNineHistory
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  ThreeFlatSelectedNinePredecessorHistory t L F d ∧
  ∃ e K f J g I,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[8,8,4,2,0] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ J=K ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=0 ∧
    wordPrefix (columnSum f J) 5=[4,4,2,1,0] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g I ∧ ((t-1)-1)-1<(t-1)-1 ∧ I=J ∧
    nextWidth (columnSum g I) I=J ∧
    (∀ i, i<J → nextColumns (columnSum g I) I i=columnSum f J i) ∧
    DecimalDigits.carry (columnSum g I) I=0 ∧
    wordPrefix (columnSum g I) 5=[2,2,1,0,10] ∧
    TwoTwoOneZeroTenHistory (((t-1)-1)-1) I g
    ∧ wordPrefix (columnSum e K) 6=[8,8,4,2,0,4+5*0]
    ∧ wordPrefix (columnSum f J) 6=[4,4,2,1,0,2+2*0]
    ∧ wordPrefix (columnSum g I) 6=[2,2,1,0,10,0]
    ∧ SixthBoundaryHistory (((t-1)-1)-1) I 0 g
    ∧ wordPrefix (columnSum e K) 7=[8,8,4,2,0,4,10+F/2]
    ∧ wordPrefix (columnSum f J) 7=[4,4,2,1,0,2,5+F/4]
    ∧ wordPrefix (columnSum g I) 7=[2,2,1,0,10,0,12+F/4]
    ∧ BoundaryVZeroSeventhNineHistory (((t-1)-1)-1) I (12+F/4) g
    ∧ BoundarySelectedNinePredecessorHistory (((t-1)-1)-1) I (12+F/4) g
    ∧ BoundarySmallNineHistory (((t-1)-1)-1) I (12+F/4) g

theorem refine_three_flat_small_nine_history
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSelectedNinePredecessorHistory t L F d) :
    ThreeFlatSmallNineHistory t L F d := by
  have hprevious := old
  obtain ⟨e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,
    hePrefix,hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,hg,hgAge,hIJ,hgWidth,
    hgMap,hgMode,hgPrefix,hTwo,he6,hf6,hg6,hSixth,he7,hf7,hg7,
    hnew,hCapSelected⟩ := hprevious.2
  have hsmall := refine_boundary_small_nine_history
    (((t-1)-1)-1) I (12+F/4) g hCapSelected
  exact ⟨old,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,
    hePrefix,hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,hg,hgAge,hIJ,hgWidth,
    hgMap,hgMode,hgPrefix,hTwo,he6,hf6,hg6,hSixth,he7,hf7,hg7,
    hnew,hCapSelected,hsmall⟩

end Actual196ThreeFlatSmallNineSingleSourceHistory

#print axioms Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history
#print axioms Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history

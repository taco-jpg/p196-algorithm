import P196.Direct196Overflow.AZeroMixedFiniteStartAlignment
import P196.Agent107FoldedTransducer.Agent107TransducerPath

/-!
SOURCE_ONLY_UNCOMPILED.
One complete original-row prefix predicate binds the fixed initial product
to the SAME r/j/i/v history and true center. The original actual caller
is retained first. This physical necessary condition is not an actual196
realization theorem and is not yet proved incompatible with either center.
No further diagnostic, new witness, row substitution or native execution.
-/
namespace Direct196Overflow.AZeroMixedWholeGuardedProduct

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroFirstHighHeadEightRoute
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedBoundaryReturns
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedRelativeNine
open Direct196Overflow.AZeroMixedReturnAlias
open Direct196Overflow.AZeroMixedReturnTerminalScope
open Direct196Overflow.AZeroMixedFiniteTerminalProjection
open Direct196Overflow.AZeroMixedFiniteStartAlignment

set_option autoImplicit false
set_option Elab.async false

def ProductOrigin : ProductNode :=
  ⟨initial 0,initial 1,initial 0,initial 1,initial 0⟩

/-- The physical prefix uses actual global coefficient functions and their
original carry maps. It retains the complete selected r/j/i/v records,
including both q9 synchronization alternatives, instead of replacing the
earlier history by an arbitrary H7 root. Actual196 clocks and membership are
not asserted by this predicate alone. -/
def CompleteGuardedProductPrefixAt
    (N m k r j i v tailMode centerMode : Nat)
    (q h g f e d : Nat → Nat) : Prop :=
  PhysicalSuffix N h g f e d ∧
  2*m+13≤N+1 ∧ carry d (N+1)=1 ∧
  wordPrefix e (m+5)=ZeroGapA.source m 10 ∧
  wordPrefix f (m+5)=ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧
  wordPrefix g (m+3)=[7,7] ++ List.replicate (m+1) 0 ∧
  wordPrefix h (m+3)=[16] ++ List.replicate (m+2) 9 ∧
  g (m+3)=7 ∧ g (m+4)=7 ∧
  carry g (m+3)=0 ∧ carry g (m+4)=0 ∧ carry g (m+5)=0 ∧
  carry g (N-(m+3))=0 ∧ carry g (N-1-(m+3))=0 ∧
  carry g (N-1-(m+4))=0 ∧ h (m+2)=9 ∧ carry h (m+3)=1 ∧
  HeadEightCenterGapAt N m k q h ∧
  FirstHighEvenCenterAt N k h g f e d ∧
  FirstHighPostAt N (m+6) h g f e d ∧
  HeadEightRouteAt N m q ∧ h (m+3)=16 ∧
  SuffixOutcome N (m+5) h g f e d ∧
  N=2*(k+1) ∧
  actualNode N 0 q h g f e=ProductOrigin ∧ q 0=8 ∧ h 0=16 ∧
  carry q 1=0 ∧ carry q ((N-1)-1)=0 ∧
  r<k ∧
  HighZeroTail (actualState N g r) (actualState N f r)
    (actualState (N+1) e r) ∧
  Balance (actualState (N-1) h r) 0 ∧ g (r+1)=12 ∧ g (r+3)=9 ∧
  SelectedA22TerminalAt N k (r+4) j i q h g f e d ∧
  NineSevenHistoryAt N k (r+4) i v q h g f e d ∧
  UniformRelativeNineAt N i v 7 q h g f e d ∧
  ((tailMode=0 ∧
      FourteenSevenReturnAt N k i v q h g f e d ∧
      SynchronizedCarryInterval (N-1) (r+4) (v+1) q h ∧
      ¬ InteriorReturnControl N (v+1) h g f e) ∨
    (tailMode=1 ∧
      SeventeenSevenReturnAt N k i v q h g f e d ∧
      (q v≠9 → SynchronizedCarryInterval (N-1) (r+4) (v+2) q h) ∧
      ¬ InteriorReturnControl N (v+2) h g f e)) ∧
  ((centerMode=0 ∧ q k=8 ∧ carry q (k+1)=0) ∨
    (centerMode=1 ∧ q k=18 ∧ carry q (k+1)=1)) ∧
  (∀ u, 0<u → u≤k+1 → ProductBounds (actualNode N u q h g f e)) ∧
  (∀ u, u≤k →
    ProductCell (actualNode N u q h g f e) (actualNode N (u+1) q h g f e)
      (q u) (h u) (g u) (f u) (e u) (d u)) ∧
  CenterBlock (actualNode N k q h g f e)
    (actualNode N (k+1) q h g f e) centerMode

theorem actual_complete_guarded_prefix
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat)
    (given : OriginalH7StartAlignedAt tailMode centerMode t L m k r j i v d e f g h p) :
    OriginalH7StartAlignedAt tailMode centerMode t L m k r j i v d e f g h p ∧
    CompleteGuardedProductPrefixAt (L-1) m k r j i v tailMode centerMode
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      (columnSum g (L-1)) (columnSum f (L-1))
      (columnSum e L) (columnSum d L) := by
  let N := L-1
  let W := N-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g N
  let F := columnSum f N
  let E := columnSum e L
  let D := columnSum d L
  have actualCase := given.1
  have guarded := actualCase.1
  have original : OriginalMixedCenterAt t L m k d e f g h p :=
    guarded.1.1
  have rows : PhysicalSuffix N H G F E D := original.post.1
  have width : N=2*(k+1) := original.center.1
  obtain ⟨_pWidth,pAd,pEnd,pMap,_pRest⟩ := original.gap.1
  obtain ⟨_pCan,_hCan,hZero,_end,_digits,_map,_ad,_accepts,_terminal,
    pZero,pLowOne,pHighOne⟩ := original.older
  obtain ⟨_clock,_parent,beforeR,rTail,rBalance,twelve,nine,selected,history⟩ :=
    guarded
  obtain ⟨_oldCase,_positive,_before,_start,_bounds,_cells,centerBlock⟩ :=
    given.2.1
  have uniform : UniformRelativeNineAt N i v 7 q H G F E D := history.1.1
  have outerWidth : N+1=L := by
    have lower := original.branchWidth
    dsimp only [N]
    omega
  have suppliedRTail : HighZeroTail (actualState N G r) (actualState N F r)
      (actualState (N+1) E r) := by
    simpa only [outerWidth] using rTail
  have suppliedBranchWidth : 2*m+13≤N+1 := by
    simpa only [outerWidth] using original.branchWidth
  have dEnd : carry D (N+1)=1 := by
    simpa only [outerWidth] using original.currentOverflow
  obtain ⟨_gCan,_gEnd,gPrefix,_hCanHistory,_hEnd,hPrefix,_gMap,_hMap,
    gAtThree,gAtFour,gLowThree,gLowFour,gLowFive,gHighThree,gHighFour,
    gHighFive,hBefore,hLowAfter⟩ := original.history
  have modes := actualCase.2.1
  have centers := actualCase.2.2
  have kPositive : 0<k := by
    have lower := original.gap.2.1
    omega
  have origin : actualNode N 0 q H G F E=ProductOrigin := by
    unfold actualNode ProductOrigin
    rw [actual_initial W q pAd,actual_initial W H rows.hAd,
      actual_initial N G rows.gAd,actual_initial N F rows.fAd,
      actual_initial (N+1) E rows.eAd,
      pEnd,rows.hEnd,rows.gEnd,rows.fEnd,rows.eEnd]
  refine ⟨given,?_⟩
  change CompleteGuardedProductPrefixAt N m k r j i v tailMode centerMode
    q H G F E D
  refine ⟨rows,suppliedBranchWidth,dEnd,original.previousPrefix,
    original.twoPreviousPrefix,gPrefix,hPrefix,gAtThree,gAtFour,
    gLowThree,gLowFour,gLowFive,gHighThree,gHighFour,gHighFive,hBefore,hLowAfter,
    original.gap,original.center,original.post,
    original.neutral,original.firstMixed,original.suffix,width,
    origin,pZero,hZero,pLowOne,pHighOne,beforeR,suppliedRTail,rBalance,
    twelve,nine,selected,history,
    uniform,modes,centers,?_,?_,centerBlock⟩
  · intro u positive upper
    exact actual_product_bounds N u q H G F E D rows pAd pEnd
      positive (by omega)
  · intro u upper
    exact actual_product_cell N u q H G F E D rows pAd pMap (by omega)

end Direct196Overflow.AZeroMixedWholeGuardedProduct

import P196.Direct196Overflow.AZeroMixedCarryTelescoping
import P196.Foundations.LychrelDigitSums

/-!
The original selected b,K is retained in full. Its existing room and odd
nine-run parity give m+6 <= b < K <= k. Thus [m+3,K) has at least4 positions.
The original H-to-G growing equation is coupled to the SAME two adjacent
p-to-H cells, with every ordinary/reflected cut retained. Before K, the
actual predecessor pair sum is at most32. The bound stops at the original
first-high witness, and no K=k or center18 exclusion is assumed.
-/
namespace Direct196Overflow.AZeroMixedGrowingInterval

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
open Direct196Overflow.AZeroInitialZeroFirstHit
open Direct196Overflow.AZeroUniformFirstHigh
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCenterElevenResidual
open Direct196Overflow.AZeroMixedCarryTelescoping

set_option autoImplicit false
set_option Elab.async false

/-- The complete original existential tail, retaining the same b,K.
Only the bound witness name is changed from k to K. -/
def SelectedPostWitnessAt (N start b K : Nat) (h g f e d : Nat → Nat) : Prop :=
  start≤b ∧ b≤K ∧ 2*K<N ∧ (K-b)%2=1 ∧
    (∀ i, i<K → g i≤9) ∧
    (∀ i, b≤i → i<K →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-b))) ∧
    g K=14 ∧ f K=9 ∧ e K=0 ∧ d K=0 ∧
    HighTail (actualState N g (K+1)) (actualState N f (K+1))
      (actualState (N+1) e (K+1)) ∧
    Balance (actualState (N-1) h (K+1)) 9 ∧
    HighSuccessor N (K+1) h g f e d ∧
    NineTail (actualState N g K) (actualState N f K)
      (actualState (N+1) e K) ∧
    Balance (actualState (N-1) h K) 5 ∧
    (N=2*(K+1) → FirstHighEvenCenterAt N K h g f e d)

/-- A coupled physical cell with its actual source-width guards.
The conditional small-output conclusion is used only before the selected K. -/
def CoupledGrowingCellAt
    (W i : Nat) (q H G : Nat → Nat) : Prop :=
  0<i ∧ i<W ∧
  (G i+10*(carry H (i+1)+carry H (W-i+1))=
    H i+H (i-1)+carry H i+carry H (W-i)) ∧
  (2*(q (i-1)+q i)+carry q (i-1)+carry q (W-(i+1))+
      carry H i+carry H (W-i)=
    G i+10*(carry q (i+1)+carry q (W-i+1)+
      carry H (i+1)+carry H (W-i+1))+
      9*(carry q i+carry q (W-i))) ∧
  2*(q (i-1)+q i)≤G i+58 ∧
  (G i≤9 → q (i-1)+q i≤32)

/-- Whole A12 first, then the complete SAME selected original witness.
The full pre-center smallness criterion is equivalent to K=k; it is not
silently inferred when the selected first-high index is earlier. -/
def OriginalMixedGrowingAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let a := m+3
  MixedCarryTransferAt t L m k d e f g h p ∧
  ∃ b K,
    SelectedPostWitnessAt (L-1) (m+6) b K
      H G (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    a+4≤K ∧ K≤k ∧
    ((∀ i, i<k → G i≤9) ↔ K=k) ∧
    (K<k ∨ K=k) ∧
    (∀ i, a≤i → i≤K → CoupledGrowingCellAt W i q H G) ∧
    (∀ i, a≤i → i<K →
      q (i-1)+q i≤32 ∧ ¬ (17≤q (i-1) ∧ 17≤q i))

theorem actual_mixed_growing_interval
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedGrowingAt t L m k d e f g h p := by
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let a := m+3
  have old := actual_mixed_carry_transfer t L m k d e f g h p given
  have pRows := old.2.2.2.1
  have width : W=2*k+1 := old.1.2.2.1
  have outputWidth : L-1=W+1 := by dsimp [W] at *; omega
  obtain ⟨b,K,start,ordered,inside,parity,priorSmall,nines,gK,fK,eK,dK,
    high,hBalance,successor,tail,tailBalance,centerIf⟩ := given.post.2.2
  have selected : SelectedPostWitnessAt (L-1) (m+6) b K
      H G (columnSum f (L-1)) (columnSum e L) (columnSum d L) :=
    ⟨start,ordered,inside,parity,priorSmall,nines,gK,fK,eK,dK,
      high,hBalance,successor,tail,tailBalance,centerIf⟩
  have strictStart : b<K := by omega
  have lower : a+4≤K := by dsimp [a]; omega
  have upper : K≤k := by omega
  have selectedRoom : K<W := by omega
  have positiveStart : 0<a := by dsimp [a]; omega
  obtain ⟨_pCan,_hCan,_head,_pEnd,_digits,_pMap,qAd,_rest⟩ := given.older
  have hAd := given.post.1.hAd
  obtain ⟨_gCan,_gEnd,_gPrefix,_hCan,hEnd,_hPrefix,_gMap,hMap,
    _gFirst,_gSecond,_rest⟩ := given.history
  have cells : ∀ i, a≤i → i≤K → CoupledGrowingCellAt W i q H G := by
    intro i ha hK
    have ipos : 0<i := by omega
    have iroom : i<W := by omega
    have previousRoom : i-1<W := by omega
    have outputRoom : i<L-1 := by omega
    have previousIndex : i-1+1=i := by omega
    have outerPreviousIndex : W-(i-1)=W-i+1 := by omega
    have growing := next_column_overflow_interior H W i ipos iroom
      hAd.2.2.2.1 hEnd
    rw [hMap i outputRoom] at growing
    have pCurrent := pRows i iroom
    have pPrevious := pRows (i-1) previousRoom
    dsimp [CarryPair,CarryCharge] at pCurrent pPrevious
    rw [previousIndex,outerPreviousIndex] at pPrevious
    have coupled :
        2*(q (i-1)+q i)+carry q (i-1)+carry q (W-(i+1))+
          carry H i+carry H (W-i)=
        G i+10*(carry q (i+1)+carry q (W-i+1)+
          carry H (i+1)+carry H (W-i+1))+
          9*(carry q i+carry q (W-i)) := by
      omega
    have qNext := carry_bounded q W qAd.2.2.1 (i+1) (by omega)
    have qOuterPrevious := carry_bounded q W qAd.2.2.1 (W-i+1) (by omega)
    have qCurrent := carry_bounded q W qAd.2.2.1 i (by omega)
    have qOuter := carry_bounded q W qAd.2.2.1 (W-i) (by omega)
    have hNext := carry_bounded H W hAd.2.2.1 (i+1) (by omega)
    have hOuterPrevious := carry_bounded H W hAd.2.2.1 (W-i+1) (by omega)
    have hCurrent := carry_bounded H W hAd.2.2.1 i (by omega)
    have hOuter := carry_bounded H W hAd.2.2.1 (W-i) (by omega)
    have rough : 2*(q (i-1)+q i)≤G i+58 := by omega
    have small : G i≤9 → q (i-1)+q i≤32 := by
      intro low
      by_cases safe : q (i-1)+q i≤32
      · exact safe
      · have capPrevious := qAd.2.2.1 (i-1) previousRoom
        have capCurrent := qAd.2.2.1 i iroom
        have highPrevious : 15≤q (i-1) := by omega
        have highCurrent : 15≤q i := by omega
        have hPreviousLower : 10≤H (i-1) := by omega
        have hCurrentLower : 10≤H i := by omega
        have ordinary := (folded_carry_transition H W (i-1)
          previousRoom hAd.2.2.2.1).1
        rw [previousIndex] at ordinary
        have reflected := (folded_carry_transition H W i
          iroom hAd.2.2.2.1).2
        have ordinaryOne : carry H i=1 := by omega
        have reflectedOne : carry H (W-i)=1 := by omega
        omega
    exact ⟨ipos,iroom,growing,coupled,rough,small⟩
  have alignment : (∀ i, i<k → G i≤9) ↔ K=k := by
    constructor
    · intro allSmall
      by_cases equal : K=k
      · exact equal
      · have below : K<k := by omega
        have failed := allSmall K below
        omega
    · intro equal i hi
      exact priorSmall i (by omega)
  refine ⟨old,b,K,selected,lower,upper,alignment,by omega,cells,?_⟩
  intro i ha hi
  obtain ⟨_positive,_room,_growing,_coupled,_rough,small⟩ :=
    cells i ha (by omega)
  have bound := small (priorSmall i hi)
  exact ⟨bound,by omega⟩

end Direct196Overflow.AZeroMixedGrowingInterval

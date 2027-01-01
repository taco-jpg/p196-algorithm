import P196.Direct196Overflow.AZeroMixedGrowingInterval
import P196.Direct196Overflow.AZeroLowNineTransfer

/-!
The SAME first-high witness is retained. A strict following-fourteen arm
must use its already supplied LowNine exit before the true H center18.
Its complete F/E transfer and original BridgeInterior survive; neither
LowNine terminal nor a bridge return at the true center is possible.
The p-to-H-to-G pair bound is supplied across this actual post-high
corridor, without assuming the original pre-high bound past K.
The K=k arm, the following-sixteen arm and both p-center8/18 alternatives
remain. No global first-hit exclusion or new traversal selection occurs.
-/
namespace Direct196Overflow.AZeroMixedPostHighCorridor

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCenterElevenResidual
open Direct196Overflow.AZeroMixedCarryTelescoping
open Direct196Overflow.AZeroMixedGrowingInterval

set_option autoImplicit false
set_option Elab.async false

/-- The actual A13 cell derivation through the true center. Its only local
span change is i<=K to i<=k; room comes from W=2*k+1, not smallness. -/
private theorem mixed_coupled_through_center
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p)
    (old : MixedCarryTransferAt t L m k d e f g h p) :
    ∀ i, m+3≤i → i≤k →
      CoupledGrowingCellAt ((L-1)-1) i
        (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
        (columnSum g (L-1)) := by
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let a := m+3
  have pRows := old.2.2.2.1
  have width : W=2*k+1 := old.1.2.2.1
  have outputWidth : L-1=W+1 := by dsimp [W] at *; omega
  have positiveStart : 0<a := by dsimp [a]; omega
  obtain ⟨_pCan,_hCan,_head,_pEnd,_digits,_pMap,qAd,_rest⟩ := given.older
  have hAd := given.post.1.hAd
  obtain ⟨_gCan,_gEnd,_gPrefix,_hCan,hEnd,_hPrefix,_gMap,hMap,
    _gFirst,_gSecond,_rest⟩ := given.history
  have cells : ∀ i, a≤i → i≤k → CoupledGrowingCellAt W i q H G := by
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
  exact cells

/-- Both actual H balances flanking its true center, plus the reflected
G14 value. These are consequences of the complete supplied center record. -/
private theorem center_balances
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d) :
    N=2*(k+1) ∧ g k=14 ∧
      Balance (actualState (N-1) h k) 5 ∧
      Balance (actualState (N-1) h (k+1)) 9 := by
  obtain ⟨width,centers,hCenter,gCenter,fCenter,eCenter,dCenter,
    h18,hLow,hNext,hPrevious,hFollowing,hRef,hRefPrevious,hPorts,
    atCenter,afterCenter,g14,f9,e0,d0,low,balance,noRoom⟩ := center
  have gRoom : k<N := by omega
  have reflected := rows.gAd.2.2.2.1 k gRoom
  have reflectedIndex : N-1-k=k+1 := by omega
  rw [reflectedIndex] at reflected
  have current : g k=14 := by omega
  have lowValue : (actualState (N-1) h k).low=carry h k := rfl
  have highValue : (actualState (N-1) h k).high=1 := hRef
  have nextLow : (actualState (N-1) h (k+1)).low=1 := hPorts.2.1
  have nextHigh : (actualState (N-1) h (k+1)).high=carry h k := hPorts.2.2
  refine ⟨width,current,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact rows.hEnd
  · exact hLow
  · omega
  · omega
  · exact rows.hEnd
  · omega
  · omega
  · omega

/-- The supplied first-non-nine witness and its complete original transfer
are retained. Its bridge return is strictly before the true center.
The last clause is the SAME actual p pair bound over the whole corridor. -/
def MixedFourteenCorridorAt
    (N k K : Nat) (q h g f e d : Nat → Nat) : Prop :=
  ∃ j B,
    ExistingLowNineWitness N (K+2) j B h g ∧
    CompleteLowNineAt N (K+2) j B h g f e d ∧
    j+2<k ∧ BridgeInterior N (j+1) h g f e d ∧
    (∀ i, K+2≤i → i≤j →
      q (i-1)+q i≤32 ∧ ¬ (17≤q (i-1) ∧ 17≤q i))

private theorem selected_fourteen_corridor
    (N k K : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (successor : HighSuccessor N (K+1) h g f e d)
    (before : K<k) (fourteen : g (K+1)=14)
    (cells : ∀ i, K+2≤i → i≤k → CoupledGrowingCellAt (N-1) i q h g) :
    MixedFourteenCorridorAt N k K q h g f e d := by
  obtain ⟨width,gCenter,hCenter,hAfter⟩ := center_balances N k h g f e d rows center
  obtain ⟨centers,arms⟩ := successor
  rcases arms with same | sixteen
  · obtain ⟨g14,f9,e0,d0,low,balance,roomCases⟩ := same
    have corridor : 2*(K+2)≤N-1 ∧ LowNineExit N (K+2) h g := by
      rcases roomCases with meeting | corridor
      · omega
      · exact corridor
    obtain ⟨j,B,witness⟩ := corridor.2
    have completed := actual_complete_low_nine_at_witness N (K+2) j B
      h g f e d rows low balance witness
    have exit := completed.1
    obtain ⟨retained,bFour,odd,walk,values,g4,ff9,ee0,dd0,bridge,hb0,
      nextRoom,allCenters⟩ := exit
    have jBound : j≤k := by have bound := witness.2.1; omega
    have strictExit : j<k := by
      by_cases equal : j=k
      · rw [equal] at g4
        omega
      · omega
    have interior : BridgeInterior N (j+1) h g f e d := by
      rcases completed.2 with terminal | inner
      · have terminalWidth := terminal.1
        omega
      · exact inner.2
    have bridgeBefore : j+1<k := by
      rcases interior with four | seven
      · have value := four.1
        by_cases equal : j+1=k
        · rw [equal] at value
          omega
        · omega
      · have value := seven.1
        by_cases equal : j+1=k
        · rw [equal] at value
          omega
        · omega
    have returnBefore : j+2<k := by
      rcases interior with four | seven
      · obtain ⟨_g,_f,_e,_d,_tail,hb4,room⟩ := four
        have domain : j+2≤k := by omega
        by_cases equal : j+2=k
        · have supplied : Balance (actualState (N-1) h k) 4 := by
            simpa only [show j+1+1=j+2 by omega,equal] using hb4
          have leftBalance := supplied.2.2.2
          have rightBalance := hCenter.2.2.2
          omega
        · omega
      · obtain ⟨_g,_f,_e,_d,_tail,hb7,room,_domain⟩ := seven
        have domain : j+2≤k+1 := by omega
        by_cases equal : j+2=k
        · have supplied : Balance (actualState (N-1) h k) 7 := by
            simpa only [show j+1+1=j+2 by omega,equal] using hb7
          have leftBalance := supplied.2.2.2
          have rightBalance := hCenter.2.2.2
          omega
        · by_cases after : j+2=k+1
          · have supplied : Balance (actualState (N-1) h (k+1)) 7 := by
              simpa only [show j+1+1=j+2 by omega,after] using hb7
            have leftBalance := supplied.2.2.2
            have rightBalance := hAfter.2.2.2
            omega
          · omega
    refine ⟨j,B,witness,completed,returnBefore,interior,?_⟩
    intro i start through
    have output : g i≤9 := by
      by_cases last : i=j
      · rw [last]
        omega
      · have nine := (values i start (by omega)).1
        omega
    obtain ⟨_positive,_room,_growing,_coupled,_rough,small⟩ :=
      cells i start (by omega)
    have bound := small output
    exact ⟨bound,by omega⟩
  · have value := sixteen.1
    omega

/-- Whole A13 first, the same selected b,K, the actual full-cell interval,
and the strict following-fourteen corridor. Other successor arms stay in
the retained SelectedPostWitnessAt; no K=k or p-center choice is assumed. -/
def OriginalMixedPostGrowingAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  OriginalMixedGrowingAt t L m k d e f g h p ∧
  ∃ b K,
    SelectedPostWitnessAt (L-1) (m+6) b K
      H G (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    m+7≤K ∧ K≤k ∧
    ((∀ i, i<k → G i≤9) ↔ K=k) ∧
    (∀ i, m+3≤i → i≤k → CoupledGrowingCellAt W i q H G) ∧
    (K<k → G (K+1)=14 →
      MixedFourteenCorridorAt (L-1) k K q H G
        (columnSum f (L-1)) (columnSum e L) (columnSum d L))

theorem actual_mixed_post_high_corridor
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedPostGrowingAt t L m k d e f g h p := by
  have old := actual_mixed_growing_interval t L m k d e f g h p given
  obtain ⟨b,K,selected,lower,upper,alignment,modes,initialCells,initialSmall⟩ := old.2
  have allCells := mixed_coupled_through_center t L m k d e f g h p given old.1
  refine ⟨old,b,K,selected,lower,upper,alignment,allCells,?_⟩
  intro before fourteen
  obtain ⟨start,ordered,inside,parity,priorSmall,nines,gK,fK,eK,dK,
    high,hBalance,successor,tail,tailBalance,centerIf⟩ := selected
  exact selected_fourteen_corridor (L-1) k K
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1)) (columnSum g (L-1))
    (columnSum f (L-1)) (columnSum e L) (columnSum d L)
    given.post.1 given.center successor before fourteen
    (by intro i start through; exact allCells i (by omega) through)

end Direct196Overflow.AZeroMixedPostHighCorridor

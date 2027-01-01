import P196.Direct196Overflow.AZeroMixedPostHighCorridor
import P196.Direct196Overflow.AZeroHighSevenTransfer

/-!
The SAME selected first-high boundary either is the retained true center,
or returns strictly inside it to one of four exact existing controls.
The following-sixteen arm uses the original HighSeven complete consumer.
Its genuine H-center16 case conflicts with the SAME retained H-center18.
Both complete16 continuations remain; no p-center8/18 choice is removed.
The displayed rank is a within-row distance only, not a global exclusion.
-/
namespace Direct196Overflow.AZeroMixedBoundaryReturns

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCarryTelescoping
open Direct196Overflow.AZeroMixedGrowingInterval
open Direct196Overflow.AZeroMixedPostHighCorridor

set_option autoImplicit false
set_option Elab.async false

/-- Literal private donor from A14; no classifier is reconstructed. -/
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

/-- Both complete actual HighSeven/Sixteen records remain first.
The actual return at K+4 is strictly before the retained center k.
Only the genuine next G9 arm uses the small-output p-pair bound. -/
def MixedSixteenReturnAt
    (N k K : Nat) (q h g f e d : Nat → Nat) : Prop :=
  HighSevenCompleteAt N (K+2) h g f e d ∧
  SixteenNextAt N (K+3) h g f e d ∧ K+4<k ∧
  (g (K+3)=9 → q (K+2)+q (K+3)≤32)

private theorem selected_sixteen_return
    (N k K : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (successor : HighSuccessor N (K+1) h g f e d)
    (sixteen : g (K+1)=16)
    (cells : ∀ i, K≤i → i≤k → CoupledGrowingCellAt (N-1) i q h g) :
    MixedSixteenReturnAt N k K q h g f e d := by
  obtain ⟨width,gCenter,hCenter,hAfter⟩ := center_balances N k h g f e d rows center
  obtain ⟨_width,_centers,_hInput,_gInput,_fInput,_eInput,_dInput,
    h18,_hLow,_hNext,_hPrevious,_hFollowing,_hRef,_hRefPrevious,_hPorts,
    _atCenter,_afterCenter,_g14,_f9,eZero,_d0,_low,_balance,_noRoom⟩ := center
  obtain ⟨centers,arms⟩ := successor
  rcases arms with fourteen | same
  · have value := fourteen.1
    omega
  · obtain ⟨g16,f14,e5,d11,high,balance,room⟩ := same
    have completed := actual_complete_high_seven N (K+2) h g f e d
      rows room high balance
    have next : SixteenNextAt N (K+3) h g f e d := by
      rcases completed.2 with meeting | interior
      · have meetingWidth := meeting.1
        have wrongCenter := meeting.2.2.1
        have index : K+2-1=k := by omega
        rw [index] at wrongCenter
        omega
      · exact interior.2
    obtain ⟨tail,hb9,nextRoom,nextCenters,nextArms⟩ := next
    have nextE : e (K+3)=5 := by
      rcases nextArms with nine | fourteen
      · exact nine.2.2.1
      · exact fourteen.2.2.1
    have weak : K+3≤k+1 := by omega
    have beforeCenter : K+3<k := by
      have notAfter : K+3≠k+1 := by
        intro equal
        rw [equal] at nextE
        omega
      have domain : K+3≤k := by omega
      by_cases equal : K+3=k
      · have supplied : Balance (actualState (N-1) h k) 9 := by
          simpa only [equal] using hb9
        have leftBalance := supplied.2.2.2
        have rightBalance := hCenter.2.2.2
        omega
      · omega
    have returnBefore : K+4<k := by
      have domain : K+4≤k := by omega
      rcases nextArms with nine | fourteen
      · obtain ⟨_g,_f,_e,_d,_fh,_tail,hb0,_room⟩ := nine
        by_cases equal : K+4=k
        · have supplied : Balance (actualState (N-1) h k) 0 := by
            simpa only [show K+3+1=K+4 by omega,equal] using hb0
          have leftBalance := supplied.2.2.2
          have rightBalance := hCenter.2.2.2
          omega
        · omega
      · obtain ⟨_g,_f,_e,_d,_fh,low,_hb5,_room⟩ := fourteen
        by_cases equal : K+4=k
        · have zeroHigh : carry g (N-k)=0 := by
            simpa only [actualState,show K+3+1=K+4 by omega,equal]
              using low.1.2.2
          have kRoom : k<N := by omega
          have quotient := (folded_carry_transition g N k
            kRoom rows.gAd.2.2.2.1).2
          omega
        · omega
    refine ⟨completed,⟨tail,hb9,nextRoom,nextCenters,nextArms⟩,returnBefore,?_⟩
    intro nine
    obtain ⟨_positive,_room,_growing,_coupled,_rough,small⟩ :=
      cells (K+3) (by omega) (by omega)
    have bound := small (by omega)
    simpa only [show K+3-1=K+2 by omega] using bound

/-- Four exact existing physical controls; their actual F/E reflected bits
and delay fields remain inside the original predicates. -/
def InteriorReturnControl
    (N r : Nat) (h g f e : Nat → Nat) : Prop :=
  (NineTail (actualState N g r) (actualState N f r)
      (actualState (N+1) e r) ∧ Balance (actualState (N-1) h r) 4) ∨
  (SevenExit (actualState N g r) (actualState N f r)
      (actualState (N+1) e r) ∧ Balance (actualState (N-1) h r) 7) ∨
  (HighZeroTail (actualState N g r) (actualState N f r)
      (actualState (N+1) e r) ∧ Balance (actualState (N-1) h r) 0) ∨
  (LowNine (actualState N g r) (actualState N f r)
      (actualState (N+1) e r) ∧ Balance (actualState (N-1) h r) 5)

/-- Complete selected-center versus strict actual-return alternative.
The distance decreases only within the SAME fixed row. -/
def SelectedBoundaryReturnAt
    (N k K : Nat) (h g f e d : Nat → Nat) : Prop :=
  (K=k ∧ FirstHighEvenCenterAt N K h g f e d) ∨
  ∃ r, K<r ∧ r<k ∧ k-r<k-K ∧
    ¬ (∀ i, i<r → g i≤9) ∧ InteriorReturnControl N r h g f e

def OriginalMixedBoundaryReturnsAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  OriginalMixedPostGrowingAt t L m k d e f g h p ∧
  ∃ b K,
    SelectedPostWitnessAt (L-1) (m+6) b K
      H G (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    m+7≤K ∧ K≤k ∧
    ((∀ i, i<k → G i≤9) ↔ K=k) ∧
    (∀ i, m+3≤i → i≤k → CoupledGrowingCellAt W i q H G) ∧
    (K<k → G (K+1)=14 →
      MixedFourteenCorridorAt (L-1) k K q H G
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)) ∧
    (G (K+1)=16 →
      MixedSixteenReturnAt (L-1) k K q H G
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)) ∧
    SelectedBoundaryReturnAt (L-1) k K
      H G (columnSum f (L-1)) (columnSum e L) (columnSum d L)

theorem actual_mixed_boundary_returns
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedBoundaryReturnsAt t L m k d e f g h p := by
  have old := actual_mixed_post_high_corridor t L m k d e f g h p given
  obtain ⟨b,K,selected,lower,upper,alignment,allCells,fourteen⟩ := old.2
  have retained := selected
  obtain ⟨start,ordered,inside,parity,priorSmall,nines,gK,fK,eK,dK,
    high,hBalance,successor,tail,tailBalance,centerIf⟩ := selected
  have sixteen :
      columnSum g (L-1) (K+1)=16 →
      MixedSixteenReturnAt (L-1) k K
        (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
        (columnSum g (L-1)) (columnSum f (L-1))
        (columnSum e L) (columnSum d L) := by
    intro next
    exact selected_sixteen_return (L-1) k K
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      (columnSum g (L-1)) (columnSum f (L-1))
      (columnSum e L) (columnSum d L)
      given.post.1 given.center successor next
      (by intro i atK through; exact allCells i (by omega) through)
  refine ⟨old,b,K,retained,lower,upper,alignment,allCells,fourteen,sixteen,?_⟩
  by_cases equal : K=k
  · exact Or.inl ⟨equal,by simpa only [equal] using given.center⟩
  · have before : K<k := by omega
    rcases successor.2 with nextFourteen | nextSixteen
    · obtain ⟨j,B,witness,completed,strict,bridge,pairs⟩ :=
        fourteen before nextFourteen.1
      refine Or.inr ⟨j+2,?_,strict,?_,?_,?_⟩
      · have start := witness.1
        omega
      · have start := witness.1
        omega
      · intro allSmall
        have start := witness.1
        have failed := allSmall K (by omega)
        omega
      · rcases bridge with four | seven
        · obtain ⟨_g,_f,_e,_d,tail,balance,_room⟩ := four
          exact Or.inl ⟨tail,balance⟩
        · obtain ⟨_g,_f,_e,_d,tail,balance,_room,_domain⟩ := seven
          exact Or.inr (Or.inl ⟨tail,balance⟩)
    · obtain ⟨completed,next,strict,pair⟩ := sixteen nextSixteen.1
      refine Or.inr ⟨K+4,by omega,strict,by omega,?_,?_⟩
      · intro allSmall
        have failed := allSmall K (by omega)
        omega
      · obtain ⟨_tail,_balance,_room,_centers,arms⟩ := next
        rcases arms with nine | fourteen
        · obtain ⟨_g,_f,_e,_d,_fh,tail,balance,_room⟩ := nine
          exact Or.inr (Or.inr (Or.inl ⟨tail,balance⟩))
        · obtain ⟨_g,_f,_e,_d,_fh,tail,balance,_room⟩ := fourteen
          exact Or.inr (Or.inr (Or.inr ⟨tail,balance⟩))

end Direct196Overflow.AZeroMixedBoundaryReturns

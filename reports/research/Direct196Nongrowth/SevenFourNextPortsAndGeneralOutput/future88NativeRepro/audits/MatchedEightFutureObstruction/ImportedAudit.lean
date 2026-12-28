import P196.Direct196Nongrowth.MatchedEightFutureObstruction
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_growing_three_and_zero_back_next_impossible
    (e d u r : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hd : Admissible (L+1) d)
    (hu : Admissible (L+1) u) (hr : Admissible (L+1) r)
    (hRoom : i+1<L)
    (hEG : carry e L=1)
    (hDNG : carry d (L+1)=0) (hUNG : carry u (L+1)=0)
    (hED : nextColumns e L (i+1)=d (i+1))
    (hDU : nextColumns d (L+1) (i+1)=u (i+1))
    (hUR : nextColumns u (L+1) (i+1)=r (i+1))
    (hFrame : e i=3 ∧ carry e (i+1)=0 ∧ backCarry e L i=0)
    (hNextLow : carry d (i+1)=1 ∧ carry u (i+1)=0)
    (hNextBack : backCarry d (L+1) (i+1)=0 ∧
      backCarry u (L+1) (i+1)=0 ∧ backCarry r (L+1) (i+1)=0) :
    False := by
  exact P196.Direct196Nongrowth.MatchedEightFutureObstruction.growing_three_and_zero_back_next_impossible e d u r L i he hd hu hr hRoom hEG hDNG hUNG hED hDU hUR hFrame hNextLow hNextBack

theorem audit_eighteen_seventeen_guard_current_ports
    (r q s : Nat → Nat) (L i z : Nat)
    (hr : Admissible L r) (hq : Admissible L q)
    (hi0 : 0<i) (hi : i<L)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hR : r i=18) (hRLow : carry r i=1) (hQLow : carry q i=1)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q L (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : ((s i) % 5 = 0 ∨
        ((s i) % 5 = 1 ∧ 2 * (carry s i+backCarry s (L+1) (i+1)) + (z) ≤ 5) ∨
        ((s i) % 5 = 2 ∧ (carry s i+backCarry s (L+1) (i+1)) = 0 ∧ (z) ≤ 1) ∨
        ((s i) % 5 = 4 ∧ ((carry s i+backCarry s (L+1) (i+1)) = 2 ∨ ((carry s i+backCarry s (L+1) (i+1)) = 1 ∧ 1 ≤ (z)))))) :
    backCarry r L (i+1)=0 ∧ q i=17 ∧ s i=16 ∧
    backCarry q L i=1 ∧ carry q (i+1)=1 := by
  exact P196.Direct196Nongrowth.MatchedEightFutureObstruction.eighteen_seventeen_guard_current_ports r q s L i z hr hq hi0 hi hRNG hQG hRQ hQS hR hRLow hQLow hQPrevious hQBackPrevious hSLow hGuard

theorem audit_matched_eight_future_impossible
    (f a e d u r q s : Nat → Nat) (N i h z : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hu : Admissible (N+3) u) (hr : Admissible (N+3) r)
    (hq : Admissible (N+3) q)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hDNG : carry d (N+3)=0) (hUNG : carry u (N+3)=0)
    (hRNG : carry r (N+3)=0) (hQG : carry q (N+3)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hDU : nextColumns d (N+3) i=u i)
    (hUR : nextColumns u (N+3) i=r i)
    (hRQ : nextColumns r (N+3) i=q i)
    (hQS : nextColumns q (N+3) i=s i)
    (hEDNext : nextColumns e (N+2) (i+1)=d (i+1))
    (hDUNext : nextColumns d (N+3) (i+1)=u (i+1))
    (hURNext : nextColumns u (N+3) (i+1)=r (i+1))
    (hPrev : f (i-1)=8+9*h ∧ a (i-1)=11 ∧ e (i-1)=6)
    (hGrowLow : carry f i=h ∧ carry a i=1 ∧ carry e i=0)
    (hGrowBackPrevious : backCarry f N (i-1)=h ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d (N+3) i=0 ∧ backCarry u (N+3) i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q (N+3) (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : ((s i) % 5 = 0 ∨
        ((s i) % 5 = 1 ∧ 2 * (carry s i+backCarry s (N+4) (i+1)) + (z) ≤ 5) ∨
        ((s i) % 5 = 2 ∧ (carry s i+backCarry s (N+4) (i+1)) = 0 ∧ (z) ≤ 1) ∨
        ((s i) % 5 = 4 ∧ ((carry s i+backCarry s (N+4) (i+1)) = 2 ∨ ((carry s i+backCarry s (N+4) (i+1)) = 1 ∧ 1 ≤ (z)))))) :
    False := by
  exact P196.Direct196Nongrowth.MatchedEightFutureObstruction.matched_eight_future_impossible f a e d u r q s N i h z hf ha he hd hu hr hq hi0 hi hFG hAG hEG hDNG hUNG hRNG hQG hFA hAE hED hDU hUR hRQ hQS hEDNext hDUNext hURNext hPrev hGrowLow hGrowBackPrevious hLow hBack hQPrevious hQBackPrevious hSLow hGuard

#print axioms P196.Direct196Nongrowth.MatchedEightFutureObstruction.growing_three_and_zero_back_next_impossible
#print axioms P196.Direct196Nongrowth.MatchedEightFutureObstruction.eighteen_seventeen_guard_current_ports
#print axioms P196.Direct196Nongrowth.MatchedEightFutureObstruction.matched_eight_future_impossible

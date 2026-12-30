import P196.DigitCarry.Flux.CentreBoundaryFlux.Clock
import P196.Periodic.Bulk.BulkLinearCharges.Iteration

/-! Exact temporal accumulation of all boundary sources. The physical
clock is obtained from the literal exterior, and the multipliers are the
source's11,2,11,2,... sequence. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges PaperAffineRuns Agent120.Neutral LatticeBand

def clockFactor (t : Nat) : Int := if t%2=0 then 11 else 2

def mixedFlux (f : Nat→Int) : Nat→Int
  | 0 => 0
  | n+1 => clockFactor n*mixedFlux f n+f n

def orbitMidpoint (seed t : Nat) : Int := midpointBoundary 10 (orbitPairs 10 seed t)
def orbitBoundary (seed L t : Nat) : Int := orbitLower seed L t+orbitMidpoint seed t

theorem clock_factor_itinerary (t : Nat) :
    clockFactor t=(if alternatingClock t then (10:Int)+1 else 2) := by
  simp only [clockFactor,alternatingClock,beq_iff_eq]
  rfl

theorem ordinary_rec2_recurrence (seed L t : Nat)
    (he : Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    Cong 99 (orbitCharge seed L (t+1))
      (clockFactor t*orbitCharge seed L t+orbitBoundary seed L t) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hL := he.1
  have hh := ordinary_step_flux 10 (by decide) (orbitDigits 10 seed t) hc L (by omega) hcut
  have hv : val 10 (orbitDigits 10 seed t)=orbit 10 seed t := val_digits 10 (by decide) _
  rw [hv] at hh
  change Cong 99 (orbitCharge seed L (t+1))
    ((if overflow 10 (orbitPairs 10 seed t)=0 then 2 else (10:Int)+1)*orbitCharge seed L t+
      orbitLower seed L t+orbitMidpoint seed t) at hh
  rw [actual_orbit_clock seed t L he hcut] at hh
  by_cases ht : t%2=0
  · simpa only [ht,if_true,Nat.one_ne_zero,if_false,clockFactor,orbitBoundary,Int.add_assoc] using hh
  · simpa only [ht,if_false,if_true,clockFactor,orbitBoundary,Int.add_assoc] using hh

theorem ordinary_rec2_trace (seed L N : Nat)
    (he : ∀ t,t<N → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : ∀ t,t<N → L<halfLength (orbitPairs 10 seed t)-1) :
    Cong 99 (orbitCharge seed L N)
      (itineraryFactor 10 alternatingClock N*orbitCharge seed L 0+
        mixedFlux (orbitBoundary seed L) N) := by
  induction N with
  | zero => simpa only [itineraryFactor,mixedFlux,Int.one_mul,Int.add_zero] using
      Cong.refl 99 (orbitCharge seed L 0)
  | succ N ih =>
    have hp := ih (fun t ht=>he t (by omega)) (fun t ht=>hcut t (by omega))
    have hn := ordinary_rec2_recurrence seed L N (he N (by omega)) (hcut N (by omega))
    have hh := hn.trans ((hp.mul_left (clockFactor N)).add (Cong.refl 99 (orbitBoundary seed L N)))
    simpa only [itineraryFactor,mixedFlux,clock_factor_itinerary,Int.mul_add,Int.mul_assoc,Int.add_assoc] using hh

private theorem int_power_add (b : Int) (a d : Nat) : b^(a+d)=b^a*b^d := by
  induction d with
  | zero => simp only [Nat.add_zero,Int.pow_zero,Int.mul_one]
  | succ d ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ,ih,Int.mul_assoc]

theorem alternating_factor192_laps (k : Nat) (hk : 0<k) :
    Cong 99 (itineraryFactor 10 alternatingClock (192*k)) 55 := by
  have hbase : Cong 99 ((22:Int)^96) 55 := by
    have hh := alternating_factor192
    rw [show 192=2*96 by decide,alternating_factor] at hh
    exact hh
  have hp : ∀ j,0<j → Cong 99 ((22:Int)^(96*j)) 55 := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro _
      by_cases hj : j=0
      · subst j; simpa only [Nat.zero_add,Nat.mul_one] using hbase
      · rw [Nat.mul_succ,int_power_add]
        have hh := ((ih (by omega)).mul_right ((22:Int)^96)).trans (hbase.mul_left 55)
        exact hh.trans (by unfold Cong; decide)
  rw [show 192*k=2*(96*k) by omega,alternating_factor]
  exact hp k hk

theorem doubling192_laps (k : Nat) : Cong 9 ((2:Int)^(192*k)) 1 := by
  have hbase : Cong 9 ((2:Int)^192) 1 := by
    apply (cong_iff_emod 9 _ _).mpr
    decide +kernel
  induction k with
  | zero => exact Cong.refl 9 1
  | succ k ih =>
    rw [Nat.mul_succ,int_power_add]
    have hh := ih.mul_right ((2:Int)^192)
    simp only [Int.one_mul] at hh
    exact hh.trans hbase

theorem mixedFlux_mod9 (f : Nat→Int) (N : Nat) :
    Cong 9 (mixedFlux f N) (weightedFlux f N) := by
  have hfactor (t : Nat) : Cong 9 (clockFactor t) 2 := by
    unfold clockFactor
    split <;> unfold Cong <;> decide
  induction N with
  | zero => exact Cong.refl 9 0
  | succ N ih =>
    exact ((ih.mul_left (clockFactor N)).trans
      ((hfactor N).mul_right (weightedFlux f N))).add (Cong.refl 9 (f N))

theorem weightedFlux_eq_sum (f : Nat→Int) (N : Nat) :
    weightedFlux f N=prefixSum (fun t=>(2:Int)^(N-1-t)*f t) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [weightedFlux,ih,prefixSum_succ]
    have he : prefixSum (fun t=>(2:Int)^(N+1-1-t)*f t) N=
        2*prefixSum (fun t=>(2:Int)^(N-1-t)*f t) N := by
      rw [←sum_mul_left]
      apply sum_congr
      intro t ht
      dsimp only
      rw [show N+1-1-t=(N-1-t)+1 by omega,Int.pow_succ]
      ac_rfl
    rw [he,show N+1-1-N=0 by omega,Int.pow_zero,Int.one_mul]

end PaperCentreBoundaryFlux

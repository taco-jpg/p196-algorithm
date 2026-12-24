import P196.DigitCarry.Flux.CentreBoundaryFlux.Exterior
import P196.DigitCarry.Flux.CentreBoundaryFlux.Return

/-! The192-step return length is forced by the actual alternating
overflow clock and the number of inserted48-cell exterior periods. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

theorem orbit_pair_bounds (seed t : Nat) :
    ∀ x∈orbitPairs 10 seed t,x≤18 := by
  exact MovingWall.NineWire.pairs_bound _
    (MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)).1

theorem actual_orbit_clock (seed t L : Nat)
    (he : Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    overflow 10 (orbitPairs 10 seed t)=(if t%2=0 then 1 else 0) := by
  have hn : 0<(orbitPairs 10 seed t).length := by unfold halfLength at hcut; omega
  exact physical_outer_overflow _ (pairs_reverse _) (orbit_pair_bounds seed t) hn t he.2.1

theorem orbit_pair_step (seed t L : Nat)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    orbitPairs 10 seed (t+1)=pairs (normalizedDigits 10 (orbitPairs 10 seed t)) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hne : orbitDigits 10 seed t≠[] := by
    intro hn
    have he : orbitPairs 10 seed t=[] := by rw [orbitPairs,hn]; rfl
    rw [he] at hcut
    simp [halfLength] at hcut
  have hh := normalized_pair_digits 10 (by decide) (orbitDigits 10 seed t) hne hc
  have hv : val 10 (orbitDigits 10 seed t)=orbit 10 seed t := val_digits 10 (by decide) _
  rw [hv] at hh
  change orbitDigits 10 seed (t+1)=normalizedDigits 10 (orbitPairs 10 seed t) at hh
  rw [orbitPairs,hh]

theorem orbit_pair_length_step (seed t L : Nat)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    (orbitPairs 10 seed (t+1)).length=(orbitPairs 10 seed t).length+
      overflow 10 (orbitPairs 10 seed t) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hg : overflow 10 (orbitPairs 10 seed t)≤1 := pair_carry_le_one 10 (by decide) _ hc
  rw [orbit_pair_step seed t L hcut,length_pairs,normalizedDigits_length 10 _ hg]
  rfl

theorem alternating_length_growth (seed L n : Nat)
    (he : ∀ t,t<2*n → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : ∀ t,t<2*n → L<halfLength (orbitPairs 10 seed t)-1) :
    (orbitPairs 10 seed (2*n)).length=(orbitPairs 10 seed 0).length+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun t ht=>he t (by omega)) (fun t ht=>hcut t (by omega))
    have h0 := orbit_pair_length_step seed (2*n) L (hcut _ (by omega))
    have h1 := orbit_pair_length_step seed (2*n+1) L (hcut _ (by omega))
    have hg0 := actual_orbit_clock seed (2*n) L (he _ (by omega)) (hcut _ (by omega))
    have hg1 := actual_orbit_clock seed (2*n+1) L (he _ (by omega)) (hcut _ (by omega))
    simp only [show (2*n)%2=0 by omega,if_true] at hg0
    simp only [show (2*n+1)%2≠0 by omega,if_false] at hg1
    rw [hg0] at h0
    rw [hg1] at h1
    rw [show 2*(n+1)=(2*n+1)+1 by omega,h1,h0,hp]
    omega

theorem rec2_return_time (seed L T t r k : Nat) (hphase : T%8=0)
    (he : ∀ u,u<T → Rec2Exterior (orbitPairs 10 seed u) u L)
    (hcut : ∀ u,u<T → L<halfLength (orbitPairs 10 seed u)-1)
    (hr : CentreReturn (orbitPairs 10 seed 0) (orbitPairs 10 seed T) t r L k) :
    T=192*k := by
  have hT : T=8*(T/8) := by omega
  have hT2 : T=2*(4*(T/8)) := by omega
  have hn := alternating_length_growth seed L (4*(T/8))
    (fun u hu=>he u (by omega)) (fun u hu=>hcut u (by omega))
  rw [←hT2] at hn
  have hhalf : halfLength (orbitPairs 10 seed T)=halfLength (orbitPairs 10 seed 0)+2*(T/8) := by
    unfold halfLength
    rw [hn]
    omega
  have hh := hr.length
  omega

end PaperCentreBoundaryFlux

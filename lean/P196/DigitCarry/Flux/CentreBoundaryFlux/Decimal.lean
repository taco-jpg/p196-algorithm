import P196.DigitCarry.Flux.CentreBoundaryFlux.Physical
import P196.DigitCarry.Flux.MovingCorridorFlux.OrdinaryOrbit

/-! Decimal reduction of the physical midpoint law and its temporal
iteration on canonical ordinary reverse-add digits. The central source
is the source paper's four-case expression; no carry recurrence is
assumed at the public ordinary-orbit interface. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

def centreCharge (b : Nat) (P : List Nat) (L : Nat) : Int :=
  weightedWindow b (coeffField P) L (halfLength P)

def centralSource (P : List Nat) : Int :=
  let h := halfLength P
  if P.length % 2 = 0 then
    if overflow 10 P = 0 then 0 else outputDigit 10 P h
  else if overflow 10 P = 0 then
    lowCarryField 10 P (h-1) - lowCarryField 10 P h
  else -coeffField P (h-1)

theorem decimal_ten_mod9 : Cong 9 10 1 := by unfold Cong; decide

theorem decimal_power_mod9 (n : Nat) : Cong 9 ((10 : Int)^n) 1 := by
  have ho : (1 : Int)^n=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ, ih, Int.mul_one]
  have h := decimal_ten_mod9.pow n
  rwa [ho] at h

theorem physical_central_mod9 (P : List Nat) :
    Cong 9 (midpointBoundary 10 P) (centralSource P) := by
  by_cases he : P.length % 2 = 0 <;> by_cases hg : overflow 10 P = 0
  · simp only [midpointBoundary, centralSource, he, hg, if_true]
    have hp := (decimal_power_mod9 (halfLength P-1)).mul_right
      ((1-10)*lowCarryField 10 P (halfLength P))
    have hz : Cong 9 ((1-10)*lowCarryField 10 P (halfLength P)) 0 := by
      unfold Cong
      exact ⟨-lowCarryField 10 P (halfLength P), by omega⟩
    exact hp.trans (by simpa only [Int.one_mul] using hz)
  · simp only [midpointBoundary, centralSource, he, hg, if_true, if_false]
    have hp := (decimal_power_mod9 (halfLength P-1)).mul_right
      (10*outputDigit 10 P (halfLength P))
    have hz := decimal_ten_mod9.mul_right (outputDigit 10 P (halfLength P))
    simp only [Int.one_mul] at hp hz
    exact hp.trans hz
  · simp only [midpointBoundary, centralSource, he, hg, if_true, if_false]
    have hp := (decimal_power_mod9 (halfLength P-1)).mul_right
      (lowCarryField 10 P (halfLength P-1)-10*lowCarryField 10 P (halfLength P))
    have hz := (Cong.refl 9 (lowCarryField 10 P (halfLength P-1))).sub
      (decimal_ten_mod9.mul_right (lowCarryField 10 P (halfLength P)))
    simp only [Int.one_mul] at hp hz
    exact hp.trans hz
  · simp only [midpointBoundary, centralSource, he, hg, if_false]
    have hp := (decimal_power_mod9 (halfLength P-1)).mul_right
      (-10*coeffField P (halfLength P-1)+(1-10)*lowCarryField 10 P (halfLength P))
    have hz : Cong 9 (-10*coeffField P (halfLength P-1)+(1-10)*lowCarryField 10 P (halfLength P))
        (-coeffField P (halfLength P-1)) := by
      unfold Cong
      exact ⟨-coeffField P (halfLength P-1)-lowCarryField 10 P (halfLength P), by omega⟩
    simp only [Int.one_mul] at hp
    exact hp.trans hz

theorem ordinary_decimal_flux (D : List Nat) (hD : Canonical 10 D)
    (L : Nat) (hL : 2 ≤ L) (hcut : L < halfLength (pairs D)-1) :
    Cong 9 (centreCharge 10 (pairs (digits 10 (step 10 (val 10 D)))) L)
      (2*centreCharge 10 (pairs D) L + lowerBoundary 10 (pairs D) L + centralSource (pairs D)) := by
  have ht := ordinary_step_flux 10 (by decide) D hD L hL hcut
  have h9 : Cong 9 (centreCharge 10 (pairs (digits 10 (step 10 (val 10 D)))) L)
      ((if overflow 10 (pairs D)=0 then 2 else (10 : Int)+1)*centreCharge 10 (pairs D) L+
        lowerBoundary 10 (pairs D) L+midpointBoundary 10 (pairs D)) :=
    Int.dvd_trans (by decide : (9 : Int) ∣ modulus 10) ht
  have hm : Cong 9 (if overflow 10 (pairs D)=0 then 2 else (10 : Int)+1) 2 := by
    split <;> unfold Cong <;> decide
  exact h9.trans (((hm.mul_right (centreCharge 10 (pairs D) L)).add
    (Cong.refl 9 (lowerBoundary 10 (pairs D) L))).add (physical_central_mod9 (pairs D)))

def orbitCharge (seed L t : Nat) : Int := centreCharge 10 (orbitPairs 10 seed t) L
def orbitLower (seed L t : Nat) : Int := lowerBoundary 10 (orbitPairs 10 seed t) L
def orbitCentral (seed t : Nat) : Int := centralSource (orbitPairs 10 seed t)

theorem ordinary_decimal_recurrence (seed L t : Nat) (hL : 2 ≤ L)
    (hcut : L < halfLength (orbitPairs 10 seed t)-1) :
    Cong 9 (orbitCharge seed L (t+1))
      (2*orbitCharge seed L t+orbitLower seed L t+orbitCentral seed t) := by
  have hc : Canonical 10 (orbitDigits 10 seed t) :=
    MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hh := ordinary_decimal_flux (orbitDigits 10 seed t) hc L hL hcut
  have hv : val 10 (orbitDigits 10 seed t)=orbit 10 seed t := val_digits 10 (by decide) _
  rw [hv] at hh
  exact hh

theorem weightedFlux_add (f g : Nat → Int) (N : Nat) :
    weightedFlux (fun t => f t+g t) N = weightedFlux f N+weightedFlux g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [weightedFlux, ih, Int.mul_add]
    omega

theorem weightedFlux_congr (M : Int) (f g : Nat → Int) (N : Nat)
    (h : ∀ t, t<N → Cong M (f t) (g t)) :
    Cong M (weightedFlux f N) (weightedFlux g N) := by
  induction N with
  | zero => exact Cong.refl M 0
  | succ N ih =>
    exact ((ih (fun t ht => h t (by omega))).mul_left 2).add (h N (by omega))

theorem congruent_trace (M : Int) (Q X Z : Nat → Int) (N : Nat)
    (h : ∀ t, t<N → Cong M (Q (t+1)) (2*Q t+X t+Z t)) :
    Cong M (Q N) ((2 : Int)^N*Q 0+weightedFlux X N+weightedFlux Z N) := by
  induction N with
  | zero => simpa only [Int.pow_zero, Int.one_mul, weightedFlux, Int.add_zero] using Cong.refl M (Q 0)
  | succ N ih =>
    have hp := ih (fun t ht => h t (by omega))
    have hh := (h N (by omega)).trans (((hp.mul_left 2).add (Cong.refl M (X N))).add (Cong.refl M (Z N)))
    have he : 2*((2 : Int)^N*Q 0+weightedFlux X N+weightedFlux Z N)+X N+Z N =
        (2 : Int)^(N+1)*Q 0+weightedFlux X (N+1)+weightedFlux Z (N+1) := by
      simp only [Int.pow_succ, weightedFlux, Int.mul_add]
      have hp' : 2*((2 : Int)^N*Q 0)=(2 : Int)^N*2*Q 0 := by ac_rfl
      omega
    rwa [he] at hh

theorem ordinary_decimal_trace (seed L N : Nat) (hL : 2 ≤ L)
    (hcut : ∀ t,t<N → L<halfLength (orbitPairs 10 seed t)-1) :
    Cong 9 (orbitCharge seed L N)
      ((2 : Int)^N*orbitCharge seed L 0+
        weightedFlux (orbitLower seed L) N+weightedFlux (orbitCentral seed) N) := by
  exact congruent_trace 9 (orbitCharge seed L) (orbitLower seed L) (orbitCentral seed) N
    (fun t ht => ordinary_decimal_recurrence seed L t hL (hcut t ht))

end PaperCentreBoundaryFlux

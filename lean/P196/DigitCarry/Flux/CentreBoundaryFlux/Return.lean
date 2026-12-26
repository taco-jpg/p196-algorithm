import P196.DigitCarry.Flux.CentreBoundaryFlux.Rec2
import P196.DigitCarry.Flux.CentreBoundaryFlux.Decimal

/-! Literal return of the central coefficient suffix, with whole rec2
periods inserted in front of it. The returned charge is derived from this
coefficient equality; it is not a hypothesis of the return predicate. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges PaperAffineRuns

theorem ten_power_add (a b : Nat) : (10:Int)^(a+b)=(10:Int)^a*(10:Int)^b := by
  simpa only [Int.natCast_pow,Int.natCast_mul] using
    congrArg (fun n : Nat=>(n:Int)) (Nat.pow_add 10 a b)

theorem window_smul (a : Int) (f : Nat→Int) (L H : Nat) :
    window (fun i=>a*f i) L H=a*window f L H := by
  simp only [window,←sum_mul_left,Int.mul_sub]

theorem weighted_window_shift (f : Nat→Int) (g L H : Nat) :
    weightedWindow 10 f (L+g) (H+g)=
      (10:Int)^g*weightedWindow 10 (fun j=>f (j+g)) L H := by
  unfold weightedWindow
  rw [←window_shift]
  have he : (fun j=>(10:Int)^(j+g)*f (j+g))=
      (fun j=>(10:Int)^g*((10:Int)^j*f (j+g))) := by
    funext j
    rw [ten_power_add]
    ac_rfl
  rw [he,window_smul]

theorem decimal_periods_mod99 (k : Nat) : Cong 99 ((10:Int)^(48*k)) 1 := by
  have h48 : Cong 99 ((10:Int)^48) 1 := by
    apply (cong_iff_emod 99 _ _).mpr
    decide +kernel
  induction k with
  | zero => exact Cong.refl 99 1
  | succ k ih =>
    rw [Nat.mul_succ,ten_power_add]
    have hh:=ih.mul_right ((10:Int)^48)
    simp only [Int.one_mul] at hh
    exact hh.trans h48

theorem rec2_rotated_runs_zero (t r k : Nat) :
    Cong 99 (weightedWindow 10 (fun j=>rec2P t (r+j)) 0 (48*k)) 0 := by
  induction k with
  | zero => exact Cong.refl 99 0
  | succ k ih =>
    rw [Nat.mul_succ]
    have he : weightedWindow 10 (fun j=>rec2P t (r+j)) 0 (48*k+48)=
        weightedWindow 10 (fun j=>rec2P t (r+j)) 0 (48*k)+
        weightedWindow 10 (fun j=>rec2P t (r+j)) (48*k) (48*k+48) :=
      (window_concat _ 0 (48*k) (48*k+48)).symm
    rw [he]
    have hblock : Cong 99
        (weightedWindow 10 (fun j=>rec2P t (r+j)) (48*k) (48*k+48)) 0 := by
      have hs := weighted_window_shift (fun j=>rec2P t (r+j)) (48*k) 0 48
      simp only [Nat.zero_add] at hs
      rw [Nat.add_comm 48 (48*k)] at hs
      have hf : (fun j=>rec2P t (r+(j+48*k)))=(fun j=>rec2P t ((r+48*k)+j)) := by
        funext j
        congr 1 <;> omega
      rw [hf] at hs
      rw [hs]
      simpa only [Int.mul_zero] using (rec2_rotated_charge_zero t (r+48*k)).mul_left ((10:Int)^(48*k))
    simpa only [Int.zero_add] using ih.add hblock

/-- Exact equality of lower-half coefficient words after insertion.
The old suffix is retained coefficient for coefficient, and every new
coefficient is in the prescribed rotated rec2 row. -/
structure CentreReturn (P Q : List Nat) (t r L k : Nat) : Prop where
  cut : L≤halfLength P
  length : halfLength Q=halfLength P+48*k
  inserted : ∀ j,j<48*k → coeffField Q (L+j)=rec2P t (r+j)
  suffix : ∀ i,L≤i → i<halfLength P → coeffField Q (i+48*k)=coeffField P i

theorem returned_charge (P Q : List Nat) (t r L k : Nat)
    (hr : CentreReturn P Q t r L k) :
    Cong 99 (centreCharge 10 Q L) (centreCharge 10 P L) := by
  have hpref : Cong 99 (weightedWindow 10 (coeffField Q) L (L+48*k)) 0 := by
    have hs := weighted_window_shift (coeffField Q) L 0 (48*k)
    simp only [Nat.zero_add] at hs
    rw [Nat.add_comm (48*k) L] at hs
    have he : weightedWindow 10 (fun j=>coeffField Q (j+L)) 0 (48*k)=
        weightedWindow 10 (fun j=>rec2P t (r+j)) 0 (48*k) := by
      apply window_congr_on _ _ _ _ (by omega)
      intro j _ hj
      dsimp only
      rw [Nat.add_comm j L,hr.inserted j hj]
    rw [hs,he]
    simpa only [Int.mul_zero] using (rec2_rotated_runs_zero t r k).mul_left ((10:Int)^L)
  have hsuf : Cong 99 (weightedWindow 10 (coeffField Q) (L+48*k) (halfLength P+48*k))
      (centreCharge 10 P L) := by
    rw [weighted_window_shift]
    have he : weightedWindow 10 (fun j=>coeffField Q (j+48*k)) L (halfLength P)=
        centreCharge 10 P L := by
      apply window_congr_on _ _ _ _ hr.cut
      intro j hjL hjH
      dsimp only
      rw [hr.suffix j hjL hjH]
      rfl
    rw [he]
    simpa only [Int.one_mul] using (decimal_periods_mod99 k).mul_right (centreCharge 10 P L)
  have hh := hpref.add hsuf
  rw [show weightedWindow 10 (coeffField Q) L (L+48*k)+
      weightedWindow 10 (coeffField Q) (L+48*k) (halfLength P+48*k)=
      weightedWindow 10 (coeffField Q) L (halfLength P+48*k) from window_concat _ _ _ _] at hh
  simpa only [centreCharge,hr.length,Int.zero_add] using hh

end PaperCentreBoundaryFlux

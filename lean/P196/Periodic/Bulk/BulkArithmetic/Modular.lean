import P196.Periodic.Bulk.BulkArithmetic.Scalar
import P196.Periodic.AffineReturns.PermutationReturns.FiniteOrder

/-! Exact modular return criteria and the finite invertibility argument.
No external multiplicative-order library or unproved number-theory axiom. -/

namespace PaperBulkArithmetic

open PaperAffineDynamics

def residue (M s t : Nat) : Nat := (2^t*s)%M
def denominator (M s : Nat) : Nat := M/Nat.gcd M s

theorem residue_zero (M s : Nat) (hs : s<M) : residue M s 0=s := by
  simp [residue,Nat.mod_eq_of_lt hs]

theorem residue_succ (M s t : Nat) :
    residue M s (t+1)=(2*residue M s t)%M := by
  unfold residue
  rw [Nat.pow_succ]
  calc
    (2^t*2*s)%M=(2*(2^t*s))%M := by ac_rfl
    _=(2*((2^t*s)%M))%M := by simp only [Nat.mul_mod,Nat.mod_mod]

theorem residue_add (M s a b : Nat) :
    residue M s (a+b)=residue M (residue M s a) b := by
  simp only [residue,Nat.pow_add,Nat.mul_mod,Nat.mod_mod]
  simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem labeled_divisibility (M s m : Nat) (hs : s<M) :
    residue M s m=s ↔ M∣(2^m-1)*s := by
  have hp : 1≤2^m := Nat.two_pow_pos m
  have he : (2^m-1)*s+s=2^m*s := by
    simpa only [Nat.add_mul,Nat.one_mul] using
      congrArg (fun a => a*s) (Nat.sub_add_cancel hp)
  constructor
  · intro h
    obtain h0|⟨_,k,hk⟩ := Nat.mod_eq_iff.mp h
    · omega
    · exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    unfold residue
    have ha : 2^m*s=M*k+s := by omega
    rw [ha,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]

theorem swap_divisibility (M s m : Nat) (hp : 0<s) (hs : s<M) :
    residue M s m=M-s ↔ M∣(2^m+1)*s := by
  simpa only [residue,Nat.add_mul,Nat.one_mul] using
    (Nat.mod_eq_sub_iff (a:=2^m*s) hp (Nat.le_of_lt hs))

theorem gcd_reduction (M s x : Nat) (hM : 0<M) :
    M∣x*s ↔ denominator M s∣x := by
  have hg := Nat.gcd_pos_of_pos_left s hM
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left M s)
  constructor
  · intro h
    have hh : M∣Nat.gcd M s*x :=
      Nat.dvd_gcd_mul_iff_dvd_mul.mpr (by simpa [Nat.mul_comm] using h)
    have hh' : Nat.gcd M s*(M/Nat.gcd M s)∣Nat.gcd M s*x := by
      rw [he]; exact hh
    exact Nat.dvd_of_mul_dvd_mul_left hg hh'
  · intro h
    have hh : M∣Nat.gcd M s*x := by
      obtain ⟨k,hk⟩ := h
      refine ⟨k,?_⟩
      change x=denominator M s*k at hk
      rw [hk]
      simpa only [denominator,←Nat.mul_assoc,he]
    simpa [Nat.mul_comm] using (Nat.dvd_gcd_mul_iff_dvd_mul.mp hh)

theorem labeled_denominator (M s m : Nat) (hs : s<M) :
    residue M s m=s ↔ denominator M s∣2^m-1 := by
  rw [labeled_divisibility M s m hs,gcd_reduction M s (2^m-1) (by omega)]

theorem swap_denominator (M s m : Nat) (hp : 0<s) (hs : s<M) :
    residue M s m=M-s ↔ denominator M s∣2^m+1 := by
  rw [swap_divisibility M s m hp hs,gcd_reduction M s (2^m+1) (by omega)]

theorem denominator_gt_one (M s : Nat) (hp : 0<s) (hs : s<M) :
    1<denominator M s := by
  have hg := Nat.gcd_pos_of_pos_left s (show 0<M by omega)
  have hl := Nat.gcd_le_right s (m:=M) hp
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left M s)
  have hd := Nat.div_gcd_pos_of_pos_left s (show 0<M by omega)
  unfold denominator
  by_cases h : M/Nat.gcd M s=1
  · rw [h,Nat.mul_one] at he
    omega
  · omega

theorem odd_gcd_two (u : Nat) (hu : u%2=1) : Nat.gcd 2 u=1 := by
  rw [Nat.gcd_rec,hu]
  exact Nat.gcd_one_left 2

theorem pow_pred_odd (m : Nat) (hm : 0<m) : (2^m-1)%2=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Nat.pow_succ]
  have hp := Nat.two_pow_pos k
  omega

theorem return_two_part (M s v u m : Nat) (hm : 0<m)
    (hM : M=2^v*u) (hr : M∣(2^m-1)*s) : 2^v∣s := by
  have hd : 2^v∣M := ⟨u,hM⟩
  have hg : Nat.gcd (2^v) (2^m-1)=1 :=
    Nat.gcd_pow_left_of_gcd_eq_one (odd_gcd_two _ (pow_pred_odd m hm))
  have h := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (Nat.dvd_trans hd hr)
  simpa only [hg,Nat.one_mul] using h

def doubleResidue (u : Nat) (hu : 0<u) (x : Fin u) : Fin u :=
  ⟨(2*x.val)%u,Nat.mod_lt _ hu⟩

theorem doubleResidue_injective (u : Nat) (hu : 0<u) (hodd : u%2=1)
    (x y : Fin u) (he : doubleResidue u hu x=doubleResidue u hu y) : x=y := by
  have hm : (2*x.val)%u=(2*y.val)%u := congrArg Fin.val he
  have hx := Nat.mod_add_div (2*x.val) u
  have hy := Nat.mod_add_div (2*y.val) u
  have hqx : (2*x.val)/u<2 := (Nat.div_lt_iff_lt_mul hu).2 (by have := x.isLt; omega)
  have hqy : (2*y.val)/u<2 := (Nat.div_lt_iff_lt_mul hu).2 (by have := y.isLt; omega)
  have small (k : Nat) (hk : k<2) : k=0 ∨ k=1 := by omega
  have hdx := small ((2*x.val)/u) hqx
  have hdy := small ((2*y.val)/u) hqy
  apply Fin.ext
  rcases hdx with hdx|hdx <;> rcases hdy with hdy|hdy
  all_goals rw [hdx] at hx; rw [hdy] at hy
  all_goals simp only [Nat.mul_zero,Nat.mul_one] at hx hy
  all_goals omega

theorem doubleResidue_iter (u : Nat) (hu : 0<u) (x : Fin u) (t : Nat) :
    (iter (doubleResidue u hu) x t).val=residue u x.val t := by
  induction t with
  | zero => exact (residue_zero u x.val x.isLt).symm
  | succ t ih =>
      change (2*(iter (doubleResidue u hu) x t).val)%u=residue u x.val (t+1)
      rw [ih,residue_succ]

theorem odd_modulus_period (u : Nat) (hu : 1<u) (hodd : u%2=1) :
    ∃ m, 0<m ∧ 2^m%u=1 := by
  let x : Fin u := ⟨1,hu⟩
  obtain ⟨m,hm,he⟩ := PaperPermutationReturns.point_period (doubleResidue u (by omega))
    (doubleResidue_injective u (by omega) hodd) x
  have h := congrArg Fin.val he
  rw [doubleResidue_iter] at h
  exact ⟨m,hm,by simpa [residue,x] using h⟩

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.labeled_divisibility
#print axioms PaperBulkArithmetic.swap_divisibility
#print axioms PaperBulkArithmetic.gcd_reduction
#print axioms PaperBulkArithmetic.return_two_part
#print axioms PaperBulkArithmetic.odd_modulus_period

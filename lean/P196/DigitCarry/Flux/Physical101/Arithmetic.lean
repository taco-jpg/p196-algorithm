import P196.Foundations.SignedDigitUniqueness
import P196.Periodic.Bulk.BulkLinearCharges.Congruence
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! Integer polynomial evaluations and explicit units modulo101.
The coefficient evaluation is the existing signed Horner evaluation. -/

namespace PaperPhysical101

open PaperBulkLinearCharges Agent120.Neutral

abbrev Eq101 (a b : Int) : Prop := Cong 101 a b

instance (a b : Int) : Decidable (Eq101 a b) := by
  unfold Eq101 Cong
  exact inferInstance

@[simp] theorem int_one_pow (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Int.pow_succ,ih,Int.mul_one]

def value (x : Int) (w : List Nat) : Int := SignedDigitUniqueness.eval x (w.map Int.ofNat)

@[simp] theorem value_nil (x : Int) : value x []=0 := rfl
@[simp] theorem value_cons (x : Int) (a : Nat) (w : List Nat) :
    value x (a::w)=(a:Int)+x*value x w := rfl

theorem int_pow_add (x : Int) (a b : Nat) : x^(a+b)=x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih => simp only [Nat.add_succ,Int.pow_succ,ih,Int.mul_assoc]

theorem int_mul_pow (x y : Int) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Int.pow_succ,ih]
    ac_rfl

theorem value_append (x : Int) (u v : List Nat) :
    value x (u++v)=value x u+x^u.length*value x v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append,value_cons,ih,List.length_cons,Int.pow_succ,
      Int.mul_add,Int.mul_assoc]
    ac_rfl

theorem value_ten (w : List Nat) : value 10 w=(val 10 w:Int) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [value_cons,val_cons,Int.natCast_add,Int.natCast_mul,ih]; rfl

theorem value_zip_add (x : Int) (u v : List Nat) (hl : u.length=v.length) :
    value x (List.zipWith (·+·) u v)=value x u+value x v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.zipWith_cons_cons,value_cons,Int.natCast_add,ih v (by simpa using hl),Int.mul_add]
      omega

theorem value_pairs (x : Int) (w : List Nat) :
    value x (pairs w)=value x w+value x w.reverse :=
  value_zip_add x w w.reverse (by simp)

theorem cong_mul {a b c d : Int} (h : Eq101 a b) (k : Eq101 c d) : Eq101 (a*c) (b*d) :=
  (h.mul_right c).trans (k.mul_left b)

theorem cong_of_eq {a b : Int} (h : a=b) : Eq101 a b := h ▸ Cong.refl 101 a

theorem inverse_powers (n : Nat) : Eq101 ((10:Int)^n*(-10)^n) 1 := by
  rw [←int_mul_pow]
  have h : Eq101 ((10:Int)*(-10)) 1 := by decide
  simpa using h.pow n

theorem ten_four : Eq101 ((10:Int)^4) 1 := by decide
theorem negten_four : Eq101 ((-10:Int)^4) 1 := by decide

theorem power_mod_four (x : Int) (hx : Eq101 (x^4) 1) (n : Nat) :
    Eq101 (x^n) (x^(n%4)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<4
    · rw [Nat.mod_eq_of_lt hn]; exact Cong.refl _ _
    · have he : n=(n-4)+4 := by omega
      have hm : (n-4)%4=n%4 := by omega
      rw [he,int_pow_add]
      have hh := (hx.mul_left (x^(n-4))).trans (by simpa only [Int.mul_one] using ih (n-4) (by omega))
      simpa only [hm,←he] using hh

theorem pow10_mod (n : Nat) : Eq101 ((10:Int)^n) (10^(n%4)) := power_mod_four 10 ten_four n
theorem powneg10_mod (n : Nat) : Eq101 ((-10:Int)^n) ((-10)^(n%4)) := power_mod_four (-10) negten_four n

theorem value_reverse_inverse (w : List Nat) :
    Eq101 (10^w.length*value (-10) w) (10*value 10 w.reverse) := by
  induction w with
  | nil => simp only [value_nil,List.reverse_nil,Int.mul_zero]; exact Cong.refl _ _
  | cons a w ih =>
    simp only [List.length_cons,value_cons,List.reverse_cons,value_append,List.length_reverse,
      value_cons,value_nil,Int.mul_zero,Int.add_zero,Int.pow_succ]
    have h0 := ih.mul_left (-100)
    have hc : Eq101 (-100) 1 := by decide
    have h1 := h0.trans (by simpa only [Int.one_mul] using hc.mul_right (10*value 10 w.reverse))
    have he1 : (10^w.length*10)*((-10)*value (-10) w)=
        -100*(10^w.length*value (-10) w) := by
      calc
        _=(10*(-10))*(10^w.length*value (-10) w) := by ac_rfl
        _=_ := rfl
    have he2 : 10*(value 10 w.reverse+10^w.length*(a:Int))=
        10*value 10 w.reverse+(10^w.length*10)*(a:Int) := by
      simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    rw [Int.mul_add,he1,he2]
    exact (Cong.refl 101 ((10^w.length*10)*(a:Int))).add h1 |>.trans (cong_of_eq (by omega))

theorem value_reverse (w : List Nat) (hw : w≠[]) :
    Eq101 (value 10 w.reverse) (10^(w.length-1)*value (-10) w) := by
  have hp : 0<w.length := List.length_pos_iff.mpr hw
  have he : w.length=(w.length-1)+1 := by omega
  have h := (value_reverse_inverse w).symm.mul_left (-10)
  have hc : Eq101 ((-10:Int)*10) 1 := by decide
  have hl : Eq101 (value 10 w.reverse) ((-10)*(10*value 10 w.reverse)) := by
    simpa only [Int.one_mul,Int.mul_assoc] using (hc.mul_right (value 10 w.reverse)).symm
  have hh := hl.trans h
  have hpw : (10:Int)^w.length=10^(w.length-1)*10 := by
    calc
      _=10^((w.length-1)+1) := congrArg (fun n : Nat=>(10:Int)^n) he
      _=_ := by rw [Int.pow_succ]
  rw [hpw] at hh
  have hc' := hc.mul_right (10^(w.length-1)*value (-10) w)
  have ha : (-10)*(10^(w.length-1)*10*value (-10) w)=
      ((-10)*10)*(10^(w.length-1)*value (-10) w) := by ac_rfl
  rw [ha] at hh
  exact hh.trans (by simpa only [Int.one_mul] using hc')

theorem symmetric_inverse (w : List Nat) (hw : w≠[]) (hs : w.reverse=w) :
    Eq101 (value (-10) w) ((-10)^(w.length-1)*value 10 w) := by
  have h := (value_reverse w hw).mul_left ((-10)^(w.length-1))
  rw [hs] at h
  have hc := (inverse_powers (w.length-1)).mul_right (value (-10) w)
  have he : (-10)^(w.length-1)*(10^(w.length-1)*value (-10) w)=
      (10^(w.length-1)*(-10)^(w.length-1))*value (-10) w := by ac_rfl
  rw [he] at h
  exact ((h.trans (by simpa only [Int.one_mul] using hc))).symm

theorem denominator_unit (L : Nat) : Eq101 ((39*(-10)^L)*(57*10^L)) 1 := by
  have h := (inverse_powers L).mul_left (39*57)
  have hc : Eq101 ((39:Int)*57) 1 := by decide
  have he : (39*(-10)^L)*(57*10^L)=(39*57)*(10^L*(-10)^L) := by ac_rfl
  rw [he]
  exact h.trans (by simpa using hc)

end PaperPhysical101

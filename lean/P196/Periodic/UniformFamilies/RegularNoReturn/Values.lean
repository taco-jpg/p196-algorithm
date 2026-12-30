import P196.Periodic.UniformFamilies.RegularNoReturn.Main
import P196.Dynamics.RepunitQuotients.FiveStepReturn.Basic

/-! Equivalent integer formulas stated beside the literal source words.
The established list-value identities supply the ordinary numeric meaning. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

theorem W_value (r : Nat) : val 10 (W 10 r)=11*10^r*(10^(r+2)-1) := by
  have hn := X07FiveReturn.value_nines r
  have hv : val 10 (W 10 r)=10^r*(89+100*(val 10 (List.replicate r 9)+10^r*10)) := by
    simp only [W,val_append,List.length_replicate,X07FiveReturn.value_zeros,
      val_cons,val_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    rfl
  have hi : 89+100*(val 10 (List.replicate r 9)+10^r*10)+11=11*10^(r+2) := by
    rw [Nat.pow_add]
    change 89+100*(val 10 (List.replicate r 9)+10^r*10)+11=11*(10^r*100)
    omega
  have he : val 10 (W 10 r)+11*10^r=11*10^r*10^(r+2) := by
    calc
      val 10 (W 10 r)+11*10^r=
          10^r*(89+100*(val 10 (List.replicate r 9)+10^r*10)+11) := by
        rw [hv]
        simp only [Nat.mul_add]
        ac_rfl
      _=10^r*(11*10^(r+2)) := by rw [hi]
      _=11*10^r*10^(r+2) := by ac_rfl
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem zero_band_value (L C R : List Nat) (n : Nat) :
    val 10 (band L 0 C 0 R n)=val 10 L+10^(L.length+n)*val 10 C+
      10^(L.length+n+C.length+n)*val 10 R := by
  simp only [band,val_append,List.length_replicate,X07FiveReturn.value_zeros,
    Nat.zero_add,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,Nat.add_assoc]

theorem phase16_value (r : Nat) (hr : 7≤r) :
    val 10 (phaseWord 16 r)=1818666300*10^(2*r)+585455585*10^r+2566927 := by
  change val 10 (band [7,2,9,6,6,5,2] 0 [5,8,5,5,5,4,5,8,5] 0 [3,6,6,6,8,1,8,1] (r-7))=_
  rw [zero_band_value]
  change 2566927+10^(7+(r-7))*585455585+
    10^(7+(r-7)+9+(r-7))*18186663=_
  rw [show 7+(r-7)=r by omega,show r+9+(r-7)=2*r+2 by omega,Nat.pow_add]
  change 2566927+10^r*585455585+(10^(2*r)*100)*18186663=_
  rw [Nat.mul_assoc]
  change 2566927+10^r*585455585+10^(2*r)*1818666300=_
  ac_rfl

theorem sixteenth_integer_formula (r : Nat) (hr : 20≤r) :
    orbit 10 (val 10 (W 10 r)) 16=
      1818666300*10^(2*r)+585455585*10^r+2566927 := by
  rw [sixteen_step_table r 16 hr (by omega),phase16_value r (by omega)]

theorem explicit_integer_no_return (m r s : Nat) (hm : 1≤m)
    (hr : max 20 (2*m-22)≤r) (hs : 2≤s) :
    Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠11*10^s*(10^(s+2)-1) := by
  rw [←W_value r,←W_value s]
  exact decimal_uniform_fixed_time_no_return m r s hm hr hs

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.W_value
#print axioms PaperRegularNoReturn.W_length
#print axioms PaperRegularNoReturn.sixteenth_integer_formula
#print axioms PaperRegularNoReturn.explicit_integer_no_return

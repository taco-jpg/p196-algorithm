import P196.CarryPreimageTransducers.ParametricTwoColumns.First

/-! Actual cut ports after the first spatial edge, including the three
overflow partner digits used by the second edge. -/

namespace P196.PaperParametricTwoColumns

open PaperRepeated101100 PaperRepeated101100Exterior

theorem clock_initial (r : Nat) : clock r 0=true := rfl

theorem clock_zeros (r j : Nat) (hj : j<r) : clock r (j+1)=false := by
  simp [clock,PaperParametricRoot.schedule,List.getD_eq_getElem?_getD,
    List.getElem?_append,hj]

theorem clock_middle_left (r : Nat) : clock r (r+1)=true := by
  simp [clock,PaperParametricRoot.schedule,List.getD_eq_getElem?_getD,List.getElem?_append]

theorem clock_middle_right (r : Nat) : clock r (r+2)=true := by
  rw [show r+2=(r+1)+1 by omega]
  simp [clock,PaperParametricRoot.schedule,List.getD_eq_getElem?_getD,List.getElem?_append,
    show r+1-r=1 by omega]

theorem clock_tail (r j : Nat) (hj : j<r+1) : clock r (r+3+j)=false := by
  unfold clock
  rw [PaperParametricRoot.schedule,show r+3+j=(r+(j+2))+1 by omega,List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,List.getElem?_replicate,
    show r+(j+2)-r=j+2 by omega,hj]

theorem carry_initial (r : Nat) (m : Bool) : firstCarry r m 0=m := rfl

theorem carry_ones (r j : Nat) (m : Bool) (hj : j≤r) : firstCarry r m (j+1)=true := by
  by_cases hlt : j<r
  · simp [firstCarry,firstCarries,List.getD_eq_getElem?_getD,List.getElem?_append,hlt]
  · have he : j=r := by omega
    subst j
    simp [firstCarry,firstCarries,List.getD_eq_getElem?_getD,List.getElem?_append]

theorem carry_middle (r : Nat) (m : Bool) : firstCarry r m (r+2)=m := by
  rw [show r+2=(r+1)+1 by omega]
  simp [firstCarry,firstCarries,List.getD_eq_getElem?_getD,List.getElem?_append,
    show r+1-r=1 by omega]

theorem carry_tail (r j : Nat) (m : Bool) (hj : j<r+1) : firstCarry r m (r+3+j)=false := by
  unfold firstCarry
  rw [firstCarries,show r+3+j=(r+(j+2))+1 by omega,List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,List.getElem?_replicate,
    show r+(j+2)-r=j+2 by omega,hj]

def firstPort (r : Nat) (m : Bool) (t : Nat) : Port :=
  outputPort (base r) (clock r t) (canonicalPort (clock r t))
    (firstCoefficient r m t) (firstCarry r m t)

theorem first_source_step (r : Nat) (m : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    SourceStep (base r) (clock r t) (canonicalPort (clock r t))
      (firstCoefficient r m t) (firstCarry r m t) (firstCoefficient r m (t+1)) (firstPort r m t) :=
  ⟨(root_local_iff _ _ _ _ _).mpr (first_steps r m hr t ht),rfl⟩

theorem port_initial (r : Nat) (m : Bool) (hr : 1≤r) :
    firstPort r m 0=⟨1,bit m,bit m⟩ := by
  have hb := base_ge_four r hr
  have hc := bit_le m
  simp only [firstPort,clock_initial,carry_initial,first_initial,outputPort,canonicalPort,
    bit,if_true,Nat.add_zero,Nat.div_self (by omega : 0<base r)]
  have hlt : (if m then 1 else 0)<base r := by simpa only [bit] using (show bit m<base r by omega)
  rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

theorem port_middle (r : Nat) (m : Bool) (hr : 1≤r) :
    firstPort r m (r+2)=⟨1,bit m,bit m⟩ := by
  have hb := base_ge_four r hr
  have hc := bit_le m
  simp only [firstPort,clock_middle_right,carry_middle,first_middle r m hr,
    outputPort,canonicalPort,bit,if_true,Nat.add_zero,Nat.div_self (by omega : 0<base r)]
  have hlt : (if m then 1 else 0)<base r := by simpa only [bit] using (show bit m<base r by omega)
  rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

theorem port_ones (r j : Nat) (m : Bool) (hr : 1≤r) (hj : j≤r) :
    firstPort r m (j+1)=⟨0,1,0⟩ := by
  rw [firstPort,first_ones r m hr j hj,carry_ones r j m hj]
  by_cases hlt : j<r
  · rw [clock_zeros r j hlt]
    have hp := Nat.pow_le_pow_right (by omega : 0<2) (show j+1≤r by omega)
    have hb := base_double r
    have hpos := PaperParametricRoot.pow_pos r
    have hx : 2^(j+1)-1<base r := by omega
    simp [outputPort,canonicalPort,bit,Nat.div_eq_of_lt hx]
  · have he : j=r := by omega
    subst j
    rw [clock_middle_left]
    have hb := base_ge_four r hr
    change outputPort (base r) true (canonicalPort true) (base r-1) true=⟨0,1,0⟩
    simp [outputPort,canonicalPort,bit,Nat.div_eq_of_lt (by omega : base r-1<base r),
      show base r-1+1=base r by omega]

theorem port_tail (r j : Nat) (m : Bool) (hr : 1≤r) (hj : j<r+1) :
    firstPort r m (r+3+j)=⟨0,0,0⟩ := by
  rw [firstPort,first_powers r m hr j (by omega),carry_tail r j m hj,clock_tail r j hj]
  have hp := Nat.pow_le_pow_right (by omega : 0<2) (show j≤r by omega)
  have hb := base_double r
  have hpos := PaperParametricRoot.pow_pos r
  have hx : 2^j<base r := by omega
  simp [outputPort,canonicalPort,bit,Nat.div_eq_of_lt hx]

end P196.PaperParametricTwoColumns

import P196.CarryPreimageTransducers.ParametricTwoColumns.SecondData

/-! Every second-column carry constraint and coefficient update, including
the final temporal wrap. This proves actual SourceStep edges at all r. -/

namespace P196.PaperParametricTwoColumns

open PaperRepeated101100 PaperRepeated101100Exterior

theorem flat_local (b : Nat) (g : Bool) (hb : 2≤b) :
    LocalStep b g ⟨0,1,0⟩ (b-1) true (b-1) := by
  have he : b-1+1=b := by omega
  refine ⟨by omega,by omega,?_,?_⟩
  · simp only [bit,if_true,he,Nat.div_self (by omega : 0<b)]
  · cases g <;> simp [nextCoefficient,bit,he,Nat.mod_eq_of_lt (by omega : b-1<b)]

theorem reset_local (b : Nat) (m : Bool) (hb : 2≤b) :
    LocalStep b true ⟨1,bit m,bit m⟩ (b-1) m (bit m) := by
  have he : b-1+1=b := by omega
  cases m <;> simp only [LocalStep,nextCoefficient,bit,if_true,Bool.false_eq_true,if_false,
    Nat.add_zero,he,Nat.div_self (by omega : 0<b),Nat.div_eq_of_lt (by omega : b-1<b),
    Nat.mod_self,Nat.zero_add]
  all_goals exact ⟨by omega,by omega,trivial,trivial⟩

theorem initial_local (b : Nat) (m f : Bool) (hb : 4≤b) :
    LocalStep b true ⟨1,bit m,bit m⟩ (if m then 2*b-3 else b-2) f (b-1) := by
  have hf := bit_le f
  cases m with
  | false =>
    change LocalStep b true ⟨1,0,0⟩ (b-2) f (b-1)
    refine ⟨by omega,by omega,?_,?_⟩
    · exact Nat.div_eq_of_lt (by omega)
    · simp only [nextCoefficient,if_true,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega : b-2+1<b)]
      omega
  | true =>
    change LocalStep b true ⟨1,1,1⟩ (2*b-3) f (b-1)
    refine ⟨by omega,by omega,?_,?_⟩
    · change (2*b-3+bit f)/b=1
      exact (Nat.div_eq_iff (by omega)).mpr ⟨by omega,by omega⟩
    · simp only [nextCoefficient,if_true]
      rw [Nat.mod_eq_sub_mod (by omega : b≤2*b-3+1),
        Nat.mod_eq_of_lt (by omega : 2*b-3+1-b<b)]
      omega

theorem second_tail_next (r j : Nat) (m f : Bool) (hr : 1≤r) (hj : j≤r) :
    secondCoefficient r m (r+3+j+1)=
      2*secondCoefficient r m (r+3+j)+bit (secondCarry r m f (r+3+j)) := by
  cases m with
  | false =>
    rw [second_false_tail r j hr hj,second_false_tail_carry r j f hr hj]
    by_cases hlt : j<r
    · rw [show r+3+j+1=r+3+(j+1) by omega,second_false_tail r (j+1) hr (by omega)]
      simp only [hlt,decide_true,bit,if_true,Nat.pow_succ]
      have hp := PaperParametricRoot.pow_pos j
      omega
    · have he : j=r := by omega
      subst j
      rw [show r+3+r+1=period r by unfold period; omega,second_closed,second_initial]
      simp only [Nat.lt_irrefl,decide_false,bit,Bool.false_eq_true,if_false]
      have hb := base_double r
      have hp := PaperParametricRoot.pow_pos r
      omega
  | true =>
    by_cases hlt : j<r
    · rw [second_true_tail r j hr hlt,second_true_tail_carry r j f hr hlt]
      by_cases hnext : j+1<r
      · rw [show r+3+j+1=r+3+(j+1) by omega,second_true_tail r (j+1) hr hnext]
        simp only [hnext,decide_true,bit,if_true,Nat.pow_succ]
        have hp := PaperParametricRoot.pow_pos j
        omega
      · have he : j+1=r := by omega
        rw [show r+3+j+1=2*r+3 by omega,second_true_last r hr,he]
        simp only [Nat.lt_irrefl,decide_false,bit,Bool.false_eq_true,if_false]
        have hb := base_double r
        have hp := PaperParametricRoot.pow_pos r
        omega
    · have he : j=r := by omega
      subst j
      rw [show r+3+r=2*r+3 by omega,second_true_last r hr,second_true_last_carry]
      rw [show 2*r+3+1=period r by unfold period; omega,second_closed,second_initial]
      simp only [bit,if_true]
      have hb := base_ge_four r hr
      omega

theorem second_local_step (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    LocalStep (base r) (clock r t) (firstPort r m t) (secondCoefficient r m t)
      (secondCarry r m f t) (secondCoefficient r m (t+1)) := by
  have hb := base_ge_four r hr
  by_cases h0 : t=0
  · subst t
    rw [clock_initial,port_initial r m hr,second_initial,second_carry_initial,
      second_flat r 1 m hr (by omega) (by omega)]
    exact initial_local (base r) m f hb
  · by_cases hflat : t≤r+1
    · have hpos : 1≤t := by omega
      have hport := port_ones r (t-1) m hr (by omega)
      rw [show t-1+1=t by omega] at hport
      rw [hport,second_flat r t m hr hpos (by omega),
        second_flat_carry r t m f hr hpos hflat,
        second_flat r (t+1) m hr (by omega) (by omega)]
      exact flat_local (base r) (clock r t) (by omega)
    · by_cases hmid : t=r+2
      · subst t
        rw [clock_middle_right,port_middle r m hr,
          second_flat r (r+2) m hr (by omega) (by omega),second_middle_carry r m f hr]
        rw [show r+2+1=r+3 by omega,second_reset r m hr]
        exact reset_local (base r) m (by omega)
      · let j := t-(r+3)
        have he : t=r+3+j := by unfold j; omega
        have hj : j≤r := by unfold j period at *; omega
        rw [he,clock_tail r j (by omega),port_tail r j m hr (by omega)]
        apply (root_local_iff (base r) false _ _ _).mpr
        apply (PaperParametricRoot.zero_step_iff _ _ _ _ (by omega)).mpr
        exact ⟨second_tail_next r j m f hr hj,
          second_bounded r (r+3+j+1) m hr (by unfold period; omega)⟩

def secondPort (r : Nat) (m f : Bool) (t : Nat) : Port :=
  outputPort (base r) (clock r t) (firstPort r m t)
    (secondCoefficient r m t) (secondCarry r m f t)

theorem second_source_step (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    SourceStep (base r) (clock r t) (firstPort r m t) (secondCoefficient r m t)
      (secondCarry r m f t) (secondCoefficient r m (t+1)) (secondPort r m f t) :=
  ⟨second_local_step r m f hr t ht,rfl⟩

end P196.PaperParametricTwoColumns

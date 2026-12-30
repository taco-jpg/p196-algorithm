import P196.CarryPreimageTransducers.ParametricTwoColumns.Ports

/-! Literal formulas for the two second-column coefficient words and their
two carry choices. Values at the final time are the original coefficients. -/

namespace P196.PaperParametricTwoColumns

open PaperRepeated101100 PaperRepeated101100Exterior

def secondCoefficient (r : Nat) (m : Bool) (t : Nat) : Nat :=
  if t=0 ∨ t=period r then (if m then 2*base r-3 else base r-2)
  else if t≤r+2 then base r-1
  else if m then (if t+1=period r then base r-2 else 2^(t-(r+3)+1)-1)
  else 2^(t-(r+3))-1

def secondCarry (r : Nat) (m f : Bool) (t : Nat) : Bool :=
  if t=0 then f else if m then decide (t+2≠period r)
  else decide (t≠r+2 ∧ t+1≠period r)

theorem second_initial (r : Nat) (m : Bool) :
    secondCoefficient r m 0=(if m then 2*base r-3 else base r-2) := by
  simp [secondCoefficient]

theorem second_closed (r : Nat) (m : Bool) :
    secondCoefficient r m (period r)=secondCoefficient r m 0 := by
  simp [secondCoefficient]

theorem second_carry_initial (r : Nat) (m f : Bool) : secondCarry r m f 0=f := rfl

theorem second_flat (r t : Nat) (m : Bool) (_hr : 1≤r) (ht : 1≤t) (ht' : t≤r+2) :
    secondCoefficient r m t=base r-1 := by
  have hn : ¬ (t=0 ∨ t=period r) := by unfold period; omega
  simp only [secondCoefficient,hn,if_false,ht',if_true]

theorem second_flat_carry (r t : Nat) (m f : Bool) (_hr : 1≤r)
    (ht : 1≤t) (ht' : t≤r+1) : secondCarry r m f t=true := by
  have h0 : t≠0 := by omega
  have h1 : t+2≠period r := by unfold period; omega
  have h2 : t≠r+2 := by omega
  have h3 : t+1≠period r := by unfold period; omega
  cases m <;> simp [secondCarry,h0,h1,h2,h3]

theorem second_middle_carry (r : Nat) (m f : Bool) (hr : 1≤r) :
    secondCarry r m f (r+2)=m := by
  have h0 : r+2≠0 := by omega
  have h1 : r+2+2≠period r := by unfold period; omega
  cases m <;> simp [secondCarry,h0,h1]

theorem second_false_tail (r j : Nat) (hr : 1≤r) (hj : j≤r) :
    secondCoefficient r false (r+3+j)=2^j-1 := by
  have h0 : ¬ (r+3+j=0 ∨ r+3+j=period r) := by unfold period; omega
  have h1 : ¬ r+3+j≤r+2 := by omega
  have he : r+3+j-(r+3)=j := by omega
  simp only [secondCoefficient,h0,if_false,h1,he,Bool.false_eq_true]

theorem second_false_tail_carry (r j : Nat) (f : Bool) (hr : 1≤r) (hj : j≤r) :
    secondCarry r false f (r+3+j)=decide (j<r) := by
  have h0 : r+3+j≠0 := by omega
  have h1 : r+3+j≠r+2 := by omega
  have h2 : (r+3+j+1≠period r) ↔ j<r := by unfold period; omega
  simp [secondCarry,h0,h1,h2]

theorem second_true_tail (r j : Nat) (hr : 1≤r) (hj : j<r) :
    secondCoefficient r true (r+3+j)=2^(j+1)-1 := by
  have h0 : ¬ (r+3+j=0 ∨ r+3+j=period r) := by unfold period; omega
  have h1 : ¬ r+3+j≤r+2 := by omega
  have h2 : r+3+j+1≠period r := by unfold period; omega
  have he : r+3+j-(r+3)=j := by omega
  simp only [secondCoefficient,h0,if_false,h1,h2,he,if_true]

theorem second_true_tail_carry (r j : Nat) (f : Bool) (hr : 1≤r) (hj : j<r) :
    secondCarry r true f (r+3+j)=decide (j+1<r) := by
  have h0 : r+3+j≠0 := by omega
  have h2 : (r+3+j+2≠period r) ↔ j+1<r := by unfold period; omega
  simp [secondCarry,h0,h2]

theorem second_true_last (r : Nat) (hr : 1≤r) :
    secondCoefficient r true (2*r+3)=base r-2 := by
  have h0 : ¬ (2*r+3=0 ∨ 2*r+3=period r) := by unfold period; omega
  have h1 : ¬ 2*r+3≤r+2 := by omega
  have h2 : 2*r+3+1=period r := by unfold period; omega
  simp only [secondCoefficient,h0,if_false,h1,h2,if_true]

theorem second_true_last_carry (r : Nat) (f : Bool) : secondCarry r true f (2*r+3)=true := by
  have h0 : 2*r+3≠0 := by omega
  have h1 : 2*r+3+2≠period r := by unfold period; omega
  simp [secondCarry,h0,h1]

theorem second_reset (r : Nat) (m : Bool) (hr : 1≤r) :
    secondCoefficient r m (r+3)=bit m := by
  cases m with
  | false => simpa [bit] using second_false_tail r 0 hr (by omega)
  | true => simpa [bit] using second_true_tail r 0 hr (by omega)

theorem second_bounded (r t : Nat) (m : Bool) (hr : 1≤r) (ht : t≤period r) :
    secondCoefficient r m t≤2*base r-2 := by
  have hb := base_ge_four r hr
  have hpow := base_double r
  by_cases h0 : t=0 ∨ t=period r
  · simp only [secondCoefficient,h0,if_true]
    cases m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  · by_cases h1 : t≤r+2
    · simp only [secondCoefficient,h0,if_false,h1,if_true]
      omega
    · have ht' : t<period r := by omega
      have hj : t-(r+3)≤r := by unfold period at ht'; omega
      cases m with
      | false =>
        have hp := Nat.pow_le_pow_right (by omega : 0<2) hj
        simp only [secondCoefficient,h0,if_false,h1,Bool.false_eq_true]
        omega
      | true =>
        by_cases hlast : t+1=period r
        · simp only [secondCoefficient,h0,if_false,h1,if_true,hlast]
          omega
        · have hj' : t-(r+3)+1≤r := by unfold period at *; omega
          have hp := Nat.pow_le_pow_right (by omega : 0<2) hj'
          simp only [secondCoefficient,h0,if_false,h1,if_true,hlast]
          omega

end P196.PaperParametricTwoColumns

import P196.N228ClosingPrefix17415.EarlierScalars

namespace N228ClosingPrefix17415.FourteenNineFinite
open EarlierFinite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem odd_head_one_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 1 1 x.val r.val 1 →
      x.val=10 ∧ r.val=0 := by
  unfold oddCell
  decide +kernel

theorem odd_head_one (x r : Nat) (hx : x≤18) (hr : r≤1)
    (h : oddCell 1 1 x r 1) :
    x=10 ∧ r=0 := by
  exact odd_head_one_checked ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_second_one_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 1 0 x.val r.val (if j.val=0 then 7 else 16) →
      (x.val=3 ∧ r.val=0) ∨ (x.val=7 ∧ r.val=1) := by
  unfold oddCell
  decide +kernel

theorem odd_second_one (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=7 ∨ y=16) (h : oddCell 1 0 x r y) :
    (x=3 ∧ r=0) ∨ (x=7 ∧ r=1) := by
  rcases hy with rfl|rfl
  · exact odd_second_one_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_second_one_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_third_one_checked : ∀ hi : Fin 2, ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 0 hi.val x.val r.val (if j.val=0 then 5 else 14) →
      (hi.val=0 ∧ x.val=2 ∧ r.val=1) ∨ (hi.val=0 ∧ x.val=7 ∧ r.val=0) ∨
      (hi.val=1 ∧ x.val=12 ∧ r.val=1) ∨ (hi.val=1 ∧ x.val=17 ∧ r.val=0) := by
  unfold oddCell
  decide +kernel

theorem odd_third_one (hi x r y : Nat) (hhi : hi≤1) (hx : x≤18) (hr : r≤1)
    (hy : y=5 ∨ y=14) (h : oddCell 0 hi x r y) :
    (hi=0 ∧ x=2 ∧ r=1) ∨ (hi=0 ∧ x=7 ∧ r=0) ∨
      (hi=1 ∧ x=12 ∧ r=1) ∨ (hi=1 ∧ x=17 ∧ r=0) := by
  rcases hy with rfl|rfl
  · exact odd_third_one_checked ⟨hi,by omega⟩ ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_third_one_checked ⟨hi,by omega⟩ ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_fourth_after_two_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 0 1 x.val r.val (if j.val=0 then 2 else 11) →
      x.val=11 ∨ x.val=15 := by
  unfold oddCell
  decide +kernel

theorem odd_fourth_after_two (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=2 ∨ y=11) (h : oddCell 0 1 x r y) :
    x=11 ∨ x=15 := by
  rcases hy with rfl|rfl
  · exact odd_fourth_after_two_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_fourth_after_two_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_fourth_after_seven_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 0 0 x.val r.val (if j.val=0 then 2 else 11) →
      (x.val=1 ∧ r.val=0) ∨ (x.val=5 ∧ r.val=1) := by
  unfold oddCell
  decide +kernel

theorem odd_fourth_after_seven (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=2 ∨ y=11) (h : oddCell 0 0 x r y) :
    (x=1 ∧ r=0) ∨ (x=5 ∧ r=1) := by
  rcases hy with rfl|rfl
  · exact odd_fourth_after_seven_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_fourth_after_seven_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_fourth_after_twelve_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 1 1 x.val r.val (if j.val=0 then 2 else 11) →
      (x.val=10 ∧ r.val=1) ∨ (x.val=15 ∧ r.val=0) := by
  unfold oddCell
  decide +kernel

theorem odd_fourth_after_twelve (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=2 ∨ y=11) (h : oddCell 1 1 x r y) :
    (x=10 ∧ r=1) ∨ (x=15 ∧ r=0) := by
  rcases hy with rfl|rfl
  · exact odd_fourth_after_twelve_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_fourth_after_twelve_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_fifth_low_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 0 1 x.val r.val 14 →
      x.val=17 := by
  unfold oddCell
  decide +kernel

theorem odd_fifth_low (x r : Nat) (hx : x≤18) (hr : r≤1)
    (h : oddCell 0 1 x r 14) :
    x=17 := by
  exact odd_fifth_low_checked ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_fifth_high_checked : ∀ hi : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 1 hi.val x.val r.val 14 →
      x.val=6+10*hi.val := by
  unfold oddCell
  decide +kernel

theorem odd_fifth_high (hi x r : Nat) (hhi : hi≤1) (hx : x≤18) (hr : r≤1)
    (h : oddCell 1 hi x r 14) :
    x=6+10*hi := by
  exact odd_fifth_high_checked ⟨hi,by omega⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem even_head_ten_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    (x.val+1)%10+8+(x.val+r.val)/10=10 → x.val=1 ∨ x.val=10 := by
  decide +kernel

theorem even_head_ten (x r : Nat) (hx : x≤18) (hr : r≤1)
    (h : (x+1)%10+(8+(x+r)/10)=10) : x=1 ∨ x=10 := by
  apply even_head_ten_checked ⟨x,by omega⟩ ⟨r,by omega⟩
  simpa only [Nat.add_assoc] using h

private theorem even_second_three_checked : ∀ j : Fin 2, ∀ b : Fin 19, ∀ r : Fin 2,
    let a : Nat := if j.val=0 then 1 else 10
    (b.val+(a+1)/10)%10+(a+(b.val+r.val)/10)%10=3 → b.val=2 ∨ b.val=11 := by
  decide +kernel

theorem even_second_three (a b r : Nat) (ha : a=1 ∨ a=10)
    (hb : b≤18) (hr : r≤1)
    (h : (b+(a+1)/10)%10+(a+(b+r)/10)%10=3) : b=2 ∨ b=11 := by
  rcases ha with rfl|rfl
  · exact even_second_three_checked ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h
  · exact even_second_three_checked ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h

private theorem even_second_seven_checked : ∀ j : Fin 2, ∀ b : Fin 19, ∀ r : Fin 2,
    let a : Nat := if j.val=0 then 1 else 10
    (b.val+(a+1)/10)%10+(a+(b.val+r.val)/10)%10=7 → b.val=6 ∨ b.val=15 := by
  decide +kernel

theorem even_second_seven (a b r : Nat) (ha : a=1 ∨ a=10)
    (hb : b≤18) (hr : r≤1)
    (h : (b+(a+1)/10)%10+(a+(b+r)/10)%10=7) : b=6 ∨ b=15 := by
  rcases ha with rfl|rfl
  · exact even_second_seven_checked ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h
  · exact even_second_seven_checked ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h

private theorem even_third_two_checked : ∀ j : Fin 2, ∀ c : Fin 19, ∀ r : Fin 2,
    let b : Nat := if j.val=0 then 2 else 11
    (c.val+b/10)%10+(b+(c.val+r.val)/10)%10=2 → c.val=0 ∨ (c.val=9 ∧ r.val=1) := by
  decide +kernel

theorem even_third_two (b c r : Nat) (hb : b=2 ∨ b=11)
    (hc : c≤18) (hr : r≤1)
    (h : (c+b/10)%10+(b+(c+r)/10)%10=2) : c=0 ∨ (c=9 ∧ r=1) := by
  rcases hb with rfl|rfl
  · exact even_third_two_checked ⟨0,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h
  · exact even_third_two_checked ⟨1,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h

private theorem even_third_seven_checked : ∀ j : Fin 2, ∀ c : Fin 19, ∀ r : Fin 2,
    let b : Nat := if j.val=0 then 2 else 11
    (c.val+b/10)%10+(b+(c.val+r.val)/10)%10=7 → c.val=5 ∨ c.val=14 := by
  decide +kernel

theorem even_third_seven (b c r : Nat) (hb : b=2 ∨ b=11)
    (hc : c≤18) (hr : r≤1)
    (h : (c+b/10)%10+(b+(c+r)/10)%10=7) : c=5 ∨ c=14 := by
  rcases hb with rfl|rfl
  · exact even_third_seven_checked ⟨0,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h
  · exact even_third_seven_checked ⟨1,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h

private theorem even_third_twelve_checked : ∀ j : Fin 2, ∀ c : Fin 19, ∀ r : Fin 2,
    let b : Nat := if j.val=0 then 6 else 15
    (c.val+b/10)%10+(b+(c.val+r.val)/10)%10=12 → c.val=6 ∨ c.val=15 := by
  decide +kernel

theorem even_third_twelve (b c r : Nat) (hb : b=6 ∨ b=15)
    (hc : c≤18) (hr : r≤1)
    (h : (c+b/10)%10+(b+(c+r)/10)%10=12) : c=6 ∨ c=15 := by
  rcases hb with rfl|rfl
  · exact even_third_twelve_checked ⟨0,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h
  · exact even_third_twelve_checked ⟨1,by decide⟩ ⟨c,by omega⟩ ⟨r,by omega⟩ h

private theorem even_after_six_ten_checked : ∀ j : Fin 2, ∀ d : Fin 19, ∀ r : Fin 2,
    let c : Nat := if j.val=0 then 6 else 15
    (d.val+c/10)%10+(c+(d.val+r.val)/10)%10=10 → d.val=4 ∨ d.val=13 := by
  decide +kernel

theorem even_after_six_ten (c d r : Nat) (hc : c=6 ∨ c=15)
    (hd : d≤18) (hr : r≤1)
    (h : (d+c/10)%10+(c+(d+r)/10)%10=10) : d=4 ∨ d=13 := by
  rcases hc with rfl|rfl
  · exact even_after_six_ten_checked ⟨0,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h
  · exact even_after_six_ten_checked ⟨1,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h

private theorem even_after_six_fifteen_checked : ∀ j : Fin 2, ∀ d : Fin 19, ∀ r : Fin 2,
    let c : Nat := if j.val=0 then 6 else 15
    (d.val+c/10)%10+(c+(d.val+r.val)/10)%10=15 → (d.val=9 ∧ r.val=0) ∨ d.val=18 := by
  decide +kernel

theorem even_after_six_fifteen (c d r : Nat) (hc : c=6 ∨ c=15)
    (hd : d≤18) (hr : r≤1)
    (h : (d+c/10)%10+(c+(d+r)/10)%10=15) : (d=9 ∧ r=0) ∨ d=18 := by
  rcases hc with rfl|rfl
  · exact even_after_six_fifteen_checked ⟨0,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h
  · exact even_after_six_fifteen_checked ⟨1,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h

private theorem even_after_five_five_checked : ∀ j : Fin 2, ∀ d : Fin 19, ∀ r : Fin 2,
    let c : Nat := if j.val=0 then 5 else 14
    (d.val+c/10)%10+(c+(d.val+r.val)/10)%10=5 → d.val=0 ∨ (d.val=9 ∧ r.val=1) := by
  decide +kernel

theorem even_after_five_five (c d r : Nat) (hc : c=5 ∨ c=14)
    (hd : d≤18) (hr : r≤1)
    (h : (d+c/10)%10+(c+(d+r)/10)%10=5) : d=0 ∨ (d=9 ∧ r=1) := by
  rcases hc with rfl|rfl
  · exact even_after_five_five_checked ⟨0,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h
  · exact even_after_five_five_checked ⟨1,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ h

#print axioms odd_head_one
#print axioms odd_second_one
#print axioms odd_third_one
#print axioms odd_fourth_after_two
#print axioms odd_fourth_after_seven
#print axioms odd_fourth_after_twelve
#print axioms odd_fifth_low
#print axioms odd_fifth_high
#print axioms even_head_ten
#print axioms even_second_three
#print axioms even_second_seven
#print axioms even_third_two
#print axioms even_third_seven
#print axioms even_third_twelve
#print axioms even_after_six_ten
#print axioms even_after_six_fifteen
#print axioms even_after_five_five
end N228ClosingPrefix17415.FourteenNineFinite

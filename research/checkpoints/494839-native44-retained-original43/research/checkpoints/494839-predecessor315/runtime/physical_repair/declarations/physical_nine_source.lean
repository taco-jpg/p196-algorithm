theorem physical_nine_source (base u t l j k beta gamma : Nat)
    (hu : u≤18) (ht : t≤18) (hk : k≤1)
    (lval : l=Terminal55SevenEighth.seventh57 u 9 t (scalarCarry (base+56)))
    (jval : j=Terminal55SevenNinth.eighth57 u 9 t
      (scalar (base+56)) (scalarCarry (base+56)))
    (bval : beta=(t+scalarCarry (base+56))/10)
    (gval : gamma=(l+(j+scalarCarry (base+57))/10)/10)
    (pairs : Physical57Pairs base j ((l+k)/10)) :
    PhysicalNineSource base t j beta gamma := by
  have qu : u/10≤1 := by omega
  have quotient_bits : u/10=0 ∨ u/10=1 := by omega
  have carry : (9+u/10)/10=u/10 := by omega
  have tq : (t+u/10)/10≤1 := by omega
  have tzero : t/10≤1 := by omega
  have tone : (t+1)/10≤1 := by omega
  have mod_t := Nat.mod_add_div t 10
  have mod_t_one := Nat.mod_add_div (t+1) 10
  have mod_t_carry := Nat.mod_add_div (t+u/10) 10
  have reduce_nine : ∀ q : Nat, q≤1 → (9+q)%10=9-9*q := by
    intro q hq
    have bits : q=0 ∨ q=1 := by omega
    rcases bits with rfl | rfl <;> decide
  have reduce_fourteen : ∀ q : Nat, q≤1 → (14+q)%10=4+q := by
    intro q hq
    have bits : q=0 ∨ q=1 := by omega
    rcases bits with rfl | rfl <;> decide
  rcases pairs with ⟨rfl,pairs⟩ | ⟨rfl,pairs⟩ | ⟨rfl,pairs⟩
  · change l=(t+(9+u/10)/10)%10+(9+(t+1)/10)%10 at lval
    change j=(14+(t+(9+u/10)/10)/10)%10+(t+1)%10 at jval
    change beta=(t+1)/10 at bval
    change gamma=(l+(j+1)/10)/10 at gval
    rw [carry,reduce_nine _ tone] at lval
    rw [carry,reduce_fourteen _ tq] at jval
    have beta_bits : beta=0 ∨ beta=1 := by omega
    rw [←bval] at lval
    unfold PhysicalNineSource
    rcases pairs with ⟨rfl,ha⟩ | ⟨rfl,ha⟩ <;>
      change gamma=(l+1)/10 at gval
    all_goals
      rcases quotient_bits with hq | hq <;> rcases beta_bits with rfl | rfl
      all_goals
        simp only [hq,Nat.add_zero,Nat.mul_zero,Nat.mul_one,
          Nat.sub_zero,Nat.sub_self] at lval jval
        omega
  · change l=(t+(9+u/10)/10)%10+(9+t/10)%10 at lval
    change j=(2+(t+(9+u/10)/10)/10)%10+t%10 at jval
    change beta=t/10 at bval
    change gamma=(l+j/10)/10 at gval
    rw [carry,reduce_nine _ tzero] at lval
    rw [carry,Nat.mod_eq_of_lt (by omega : 2+(t+u/10)/10<10)] at jval
    have beta_bits : beta=0 ∨ beta=1 := by omega
    rw [←bval] at lval
    unfold PhysicalNineSource
    rcases pairs with ⟨rfl,ha⟩ | ⟨rfl,ha⟩ <;>
      change gamma=l/10 at gval
    all_goals
      rcases quotient_bits with hq | hq <;> rcases beta_bits with rfl | rfl
      all_goals
        simp only [hq,Nat.add_zero,Nat.mul_zero,Nat.mul_one,
          Nat.sub_zero,Nat.sub_self] at lval jval
        omega
  · change l=(t+(9+u/10)/10)%10+(9+t/10)%10 at lval
    change j=(8+(t+(9+u/10)/10)/10)%10+t%10 at jval
    change beta=t/10 at bval
    change gamma=(l+(j+1)/10)/10 at gval
    rw [carry,reduce_nine _ tzero] at lval
    rw [carry,Nat.mod_eq_of_lt (by omega : 8+(t+u/10)/10<10)] at jval
    have beta_bits : beta=0 ∨ beta=1 := by omega
    rw [←bval] at lval
    unfold PhysicalNineSource
    rcases pairs with ⟨rfl,ha⟩ | ⟨rfl,ha⟩ <;>
      change gamma=(l+1)/10 at gval
    all_goals
      rcases quotient_bits with hq | hq <;> rcases beta_bits with rfl | rfl
      all_goals
        simp only [hq,Nat.add_zero,Nat.mul_zero,Nat.mul_one,
          Nat.sub_zero,Nat.sub_self] at lval jval
        omega

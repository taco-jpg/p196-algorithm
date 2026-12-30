import P196.W20ScalarT240.Terminal55SevenNinthAlgebra

namespace W20ScalarT240.Terminal55SevenNinePhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def following58 (base j a : Nat) : Nat :=
  (j+a)%10+(j+scalarCarry (base+57))%10

def following59 (base h c : Nat) : Nat :=
  (scalar (base+58)+(h+c)/10)%10+(h+scalarCarry (base+58))%10

def Physical57Pairs (base j a : Nat) : Prop :=
  (base=0 ∧ ((j=10 ∧ a=1) ∨ (j=15 ∧ a=0))) ∨
  (base=80 ∧ ((j=4 ∧ a=0) ∨ (j=8 ∧ a=1))) ∨
  (base=160 ∧ ((j=12 ∧ a=0) ∨ (j=16 ∧ a=1)))

def PhysicalNineSource (base t j beta gamma : Nat) : Prop :=
  (base=0 ∧ t=5 ∧ j=10 ∧ beta=0 ∧ gamma=1) ∨
  (base=80 ∧ t=6 ∧ j=8 ∧ beta=0 ∧ gamma=1) ∨
  (base=80 ∧ t=11 ∧ j=4 ∧ beta=1 ∧ gamma=0) ∨
  (base=160 ∧ t=8 ∧ j=16 ∧ beta=0 ∧ gamma=1) ∨
  (base=160 ∧ t=13 ∧ j=12 ∧ beta=1 ∧ gamma=0)

private theorem following58_bound (base j a : Nat) : following58 base j a≤18 := by
  have h1 := Nat.mod_lt (j+a) (by decide : 0<10)
  have h2 := Nat.mod_lt (j+scalarCarry (base+57)) (by decide : 0<10)
  unfold following58
  omega

private theorem tail_zero (h c : Nat) (hh : h≤18) (hc : c≤1)
    (tail : (2+(h+c)/10)%10+h%10=4) : h=2 ∨ h=11 := by
  have quotient : (h+c)/10=0 ∨ (h+c)/10=1 := by omega
  rcases quotient with hq | hq
  · rw [hq] at tail
    change 2+h%10=4 at tail
    have remainder : h%10=h := Nat.mod_eq_of_lt (by omega)
    rw [remainder] at tail
    omega
  · rw [hq] at tail
    change 3+h%10=4 at tail
    have decomposition := Nat.mod_add_div h 10
    have div_bound : h/10≤1 := by omega
    omega

private theorem tail_eighty (h c : Nat) (hh : h≤18) (hc : c≤1)
    (tail : (8+(h+c)/10)%10+h%10=16) : h=8 ∨ h=17 := by
  have quotient : (h+c)/10=0 ∨ (h+c)/10=1 := by omega
  rcases quotient with hq | hq
  · rw [hq] at tail
    change 8+h%10=16 at tail
    have remainder : h%10=h := Nat.mod_eq_of_lt (by omega)
    rw [remainder] at tail
    omega
  · rw [hq] at tail
    change 9+h%10=16 at tail
    have decomposition := Nat.mod_add_div h 10
    have div_bound : h/10≤1 := by omega
    omega

private theorem tail_one_sixty (h c : Nat) (hh : h≤18) (hc : c≤1)
    (tail : (14+(h+c)/10)%10+(h+1)%10=10) : h=5 ∨ h=14 := by
  have quotient : (h+c)/10=0 ∨ (h+c)/10=1 := by omega
  have decomposition := Nat.mod_add_div (h+1) 10
  rcases quotient with hq | hq
  · rw [hq] at tail
    change 4+(h+1)%10=10 at tail
    have div_bound : (h+1)/10≤1 := by omega
    omega
  · rw [hq] at tail
    change 5+(h+1)%10=10 at tail
    have div_value : (h+1)/10=1 := by omega
    omega

/-- The odd57 physical exit and the same physical59 last digit constrain
the actual57 eighth digit together with its incoming low carry. -/
theorem physical57_pairs (base j a c : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hj : j≤18) (ha : a≤1) (hc : c≤1)
    (odd57 : (j+a)/10=scalarCarry (base+57))
    (tail59 : following59 base (following58 base j a) c=scalar (base+59)) :
    Physical57Pairs base j a := by
  rcases hb with rfl | rfl | rfl
  · let h := following58 0 j a
    have hh : h≤18 := following58_bound 0 j a
    have heq : h=(j+a)%10+(j+1)%10 := rfl
    change (j+a)/10=1 at odd57
    change (2+(h+c)/10)%10+h%10=4 at tail59
    have image := tail_zero h c hh hc tail59
    have linear : h+19=2*j+a := by omega
    have selected : (j=10 ∧ a=1) ∨ (j=15 ∧ a=0) := by omega
    exact Or.inl ⟨rfl,selected⟩
  · let h := following58 80 j a
    have hh : h≤18 := following58_bound 80 j a
    have heq : h=(j+a)%10+j%10 := rfl
    change (j+a)/10=0 at odd57
    change (8+(h+c)/10)%10+h%10=16 at tail59
    have image := tail_eighty h c hh hc tail59
    have linear : h=2*j+a := by omega
    have selected : (j=4 ∧ a=0) ∨ (j=8 ∧ a=1) := by omega
    exact Or.inr (Or.inl ⟨rfl,selected⟩)
  · let h := following58 160 j a
    have hh : h≤18 := following58_bound 160 j a
    have heq : h=(j+a)%10+(j+1)%10 := rfl
    change (j+a)/10=1 at odd57
    change (14+(h+c)/10)%10+(h+1)%10=10 at tail59
    have image := tail_one_sixty h c hh hc tail59
    have linear : h+19=2*j+a := by omega
    have selected : (j=12 ∧ a=0) ∨ (j=16 ∧ a=1) := by omega
    exact Or.inr (Or.inr ⟨rfl,selected⟩)

/-- The physical57 low carry is linked to the retained SAME seventh cell.
This removes the otherwise spurious moving56 alternatives. -/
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

#print axioms physical57_pairs
#print axioms physical_nine_source
end W20ScalarT240.Terminal55SevenNinePhysical

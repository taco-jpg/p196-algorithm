import Std

namespace TwoFiveScalarDiagnostic
set_option autoImplicit false
set_option maxHeartbeats 2000000
private theorem phase15_seventeen_two_five_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+c)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+c)/10)%10=2)
    (hthird : (q+p/10)%10+(q+c)%10=5) :
    p=11 ∧ q=2 ∧ c=0 := by
  have hqbit : (q+c)/10≤1 := by omega
  have hpbit : (p+(q+c)/10)/10≤1 := by omega
  have hone : (p+(q+c)/10)/10=1 := by omega
  have pvalue : p=11 := by omega
  subst p
  have hzero : (q+c)/10=0 := by omega
  have hsmall : q+c<10 := by omega
  change (q+1)%10+(q+c)%10=5 at hthird
  have hlow : q+1<10 := by omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hthird
  exact ⟨rfl,by omega,by omega⟩

private theorem phase14_seventeen_to_eleven (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (he : (p+1)%10+(17+(p+k)/10)%10=11) : p=3 ∨ p=12 := by
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at he
    change (p+1)%10+7=11 at he
    exact Or.inl (by omega)
  · rw [bit] at he
    change (p+1)%10+8=11 at he
    exact Or.inr (by omega)

private theorem phase14_eleven_two_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+c)/10)/10)%10=11)
    (hthird : (q+(p+1)/10)%10+(p+(q+c)/10)%10=2) :
    p=12 ∧ q=9 ∧ c=0 := by
  have hbit : (q+c)/10≤1 := by omega
  have dom := phase14_seventeen_to_eleven p ((q+c)/10) hp hbit hsecond
  rcases dom with rfl | rfl
  · change q%10+(3+(q+c)/10)%10=2 at hthird
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hmod] at hthird
    omega
  · change (q+1)%10+(12+(q+c)/10)%10=2 at hthird
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hmod] at hthird
    have checked : ∀ x : Fin 19, ∀ e : Fin 2,
        (x.val+1)%10+(2+(x.val+e.val)/10)=2 →
        x.val=9 ∧ e.val=0 := by
      decide +kernel
    have values := checked ⟨q,by omega⟩ ⟨c,by omega⟩ hthird
    exact ⟨rfl,values⟩


#print axioms phase14_eleven_two_inverse
end TwoFiveScalarDiagnostic

import Std
namespace W20ScalarT240.Terminal14SecondLowerBound
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase12_five_fourteen (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hout : p%10+(3+(p+c)/10)%10=8) : p=5 ∨ p=14 := by
  have hbit : (p+c)/10≤1 := by omega
  have hmod : (3+(p+c)/10)%10=3+(p+c)/10 := by omega
  rw [hmod] at hout
  omega

private theorem phase13_eight_lower (p c z : Nat)
    (hp0 : 4≤p) (hp : p≤18) (hc : c≤1)
    (hhead : 9+(8+(p+c)/10)%10=17)
    (hsecond : p%10+(p+c)%10=z) : 8≤z := by
  have hbit : (p+c)/10≤1 := by omega
  have hzero : (p+c)/10=0 := by omega
  have hsmall : p+c<10 := by omega
  have hp_small : p<10 := by omega
  rw [Nat.mod_eq_of_lt hp_small,Nat.mod_eq_of_lt hsmall] at hsecond
  omega

end W20ScalarT240.Terminal14SecondLowerBound

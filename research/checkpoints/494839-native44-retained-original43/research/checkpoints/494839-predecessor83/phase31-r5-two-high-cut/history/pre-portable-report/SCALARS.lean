import Std

namespace W20ScalarT240.Terminal31AThirdFiveTwoHighCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase27_two_high_initial (d F e G f D : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (e28 : (5+1)%10+(10+(5+d)/10)%10=F)
    (e29 : F%10+(F+e)%10=G)
    (e30 : G%10+(9+(G+f)/10)%10=D) :
    F=6 ∧ G=12+e ∧ D=2+e := by
  have q28 : (5+d)/10=0 := by omega
  rw [q28] at e28
  have six : F=6 := by omega
  have small : 6+e<10 := by omega
  rw [six,Nat.mod_eq_of_lt small] at e29
  have twelve : G=12+e := by omega
  have q30 : (G+f)/10=1 := by omega
  have rem : G%10=G-10 := by omega
  rw [q30,rem] at e30
  exact ⟨six,twelve,by omega⟩

private theorem phase26_zero_next_upper (X c C : Nat)
    (hX : X≤18) (hc : c≤1)
    (he : X%10+(0+(X+c)/10)%10=C) : C≤10 := by
  have carry : (X+c)/10≤1 := by omega
  have small : (X+c)/10<10 := by omega
  have rem : X%10<10 := Nat.mod_lt _ (by decide)
  rw [Nat.zero_add,Nat.mod_eq_of_lt small] at he
  omega

private theorem phase27_high_next_domain (C c B : Nat)
    (hC : C≤10) (hc : c≤1) (high : (C+c)/10=1)
    (he : C%10+(C+c)%10=B) : B=9 ∨ B=0 ∨ B=1 := by
  have domain : C=9 ∨ C=10 := by omega
  rcases domain with rfl | rfl
  · have one : c=1 := by omega
    simp only [one] at he
    exact Or.inl (by omega)
  · have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

private theorem phase28_five_next_domain (B d A e : Nat)
    (hB : B=9 ∨ B=0 ∨ B=1) (hd : d≤1) (he : e≤1)
    (edge : B%10+(5+(B+d)/10)%10=A)
    (high : (A+e)/10=1) : A=14 ∨ A=15 := by
  have upper : B≤9 := by rcases hB with h | h | h <;> omega
  have carry : (B+d)/10≤1 := by omega
  have low : B<10 := by omega
  have highsmall : 5+(B+d)/10<10 := by omega
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt highsmall] at edge
  rcases hB with h | h | h <;> omega

private theorem phase29_fourteen_fifteen_next (A c S : Nat)
    (hA : A=14 ∨ A=15) (hc : c≤1)
    (he : A%10+(A+c)%10=S) :
    S=8 ∨ S=9 ∨ S=10 ∨ S=11 := by
  rcases hA with rfl | rfl <;> omega

private theorem phase30_thirteen_high_next (S c V e : Nat)
    (hS : S=8 ∨ S=9 ∨ S=10 ∨ S=11)
    (hc : c≤1) (he : e≤1)
    (edge : (S+1)%10+(13+(S+c)/10)%10=V)
    (high : (V+e)/10=1) : V=12 := by
  have upper : S≤11 := by rcases hS with h | h | h | h <;> omega
  have carry : (S+c)/10≤1 := by omega
  have rem : (13+(S+c)/10)%10=3+(S+c)/10 := by omega
  rw [rem] at edge
  rcases hS with rfl | rfl | rfl | rfl <;> omega

private theorem phase31_twelve_next_domain (c U : Nat)
    (hc : c≤1) (he : 12%10+(12+c)%10=U) : U=4 ∨ U=5 := by
  omega

private theorem phase32_eight_next_lower (U c T : Nat)
    (hU : U=4 ∨ U=5) (hc : c≤1)
    (he : U%10+(8+(U+c)/10)%10=T) : 12≤T := by
  rcases hU with rfl | rfl <;> omega

end W20ScalarT240.Terminal31AThirdFiveTwoHighCut

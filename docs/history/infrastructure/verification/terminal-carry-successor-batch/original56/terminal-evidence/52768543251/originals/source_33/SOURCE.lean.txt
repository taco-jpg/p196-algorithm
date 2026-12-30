import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTailAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSeventhAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncoming
open Terminal76Boundary Terminal57FiveFourteenNineClosed
open Terminal57FiveSeventeenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def U (w d : Nat) : Nat := w%10+(w+d)%10
def T (t e : Nat) : Nat := (t+1)%10+(12+(t+e)/10)%10

theorem eighth_image54 (j : Fin 3) (x p y R S theta : Nat) :
    (step 54 (source54 j x p y ++ [R,S]) theta).getD 7 0=
      (S+(R+low6 j x p y)/10)%10+(R+(S+theta)/10)%10 := by
  have jvalues : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases jvalues with h | h | h
  · have same : j=(0 : Fin 3) := Fin.ext h
    subst j
    rfl
  · have same : j=(1 : Fin 3) := Fin.ext h
    subst j
    rfl
  · have same : j=(2 : Fin 3) := Fin.ext h
    subst j
    rfl

theorem earlier_five (j : Fin 3) (x p y K R eta : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18)
    (hK : K≤1) (hR : R≤18) (heta : eta≤1)
    (offset : (y+(y+K)/10)%10+5=9)
    (same : (R+eta)/10=K)
    (image : 5=(R+low6 j x p y)%10+(y+K)%10) :
    R=1 ∨ R=10 := by
  have L : low3 j≤1 := by
    have values := low3_bound j
    omega
  have yvalues : y=4 ∨ y=13 := by
    have qcases : (y+K)/10=0 ∨ (y+K)/10=1 := by omega
    rcases qcases with zero | one
    · have bound : y<10 := by omega
      have rem : y%10=y := Nat.mod_eq_of_lt bound
      simp only [zero,Nat.add_zero,rem] at offset
      exact Or.inl (by omega)
    · have lower : 9≤y := by omega
      have rem : (y+1)%10=y-9 := by omega
      rw [one,rem] at offset
      exact Or.inr (by omega)
  have Kvalues : K=0 ∨ K=1 := by omega
  have c4 : (x+low3 j)/10≤1 := by omega
  have c5 : (p+(x+low3 j)/10)/10≤1 := by omega
  rcases yvalues with rfl | rfl
  · have low : low6 j x p 4=0 := by
      unfold low6
      omega
    rcases Kvalues with rfl | rfl <;>
      simp only [low,Nat.add_zero] at image <;> omega
  · have low : low6 j x p 13=1 := by
      unfold low6
      omega
    rcases Kvalues with rfl | rfl <;>
      simp only [low,Nat.add_zero] at image <;> omega

theorem eighth_bound (j : Fin 3) (x p y R S eta : Nat)
    (hR : R=1 ∨ R=10) (heta : eta≤1) :
    (S+(R+low6 j x p y)/10)%10+(R+eta)%10≤11 := by
  have lowDigit : (S+(R+low6 j x p y)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  have highDigit : (R+eta)%10≤2 := by
    rcases hR with rfl | rfl <;> omega
  omega

theorem eighth_image55 (w d : Nat) :
    (step 55 [7,6,7,14,13,9,5,w] d).getD 7 0=U w d := by
  rfl

theorem seventh_image56 (t e : Nat) :
    ((step 56 [14,12,15,9,7,9,12,t] e).take 7).getD 6 0=T t e := by
  rfl

theorem small_reflected (w d : Nat)
    (hw : w≤11) (hd : d≤1) (source : (w+d)/10=1) :
    U w d=9 ∨ U w d≤3 := by
  by_cases nine : w=9
  · have done : d=1 := by omega
    subst w
    subst d
    exact Or.inl rfl
  · have lower : 10≤w := by omega
    have first : w%10=w-10 := by omega
    have second : (w+d)%10=w+d-10 := by omega
    unfold U
    rw [first,second]
    exact Or.inr (by omega)

theorem small_moving (t e : Nat) (he : e≤1)
    (small : t=9 ∨ t≤3) : T t e≤6 := by
  rcases small with rfl | upper
  · have quotient : (9+e)/10≤1 := by omega
    unfold T
    omega
  · have quotient : (t+e)/10=0 := by omega
    have remainder : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    unfold T
    rw [quotient,remainder]
    omega

def RemainingPorts (k a c x : Nat) : Prop :=
  c=1 ∧ ((k=3 ∧ a=0 ∧ x=13) ∨
    (k=7 ∧ a=0 ∧ x=11) ∨ (k=7 ∧ a=1 ∧ x=13))

theorem remaining_ports (k a c x : Nat)
    (prior : Terminal57FiveSeventeenFifthSeventeenTail.Ports k a c x)
    (notTwo : k≠2) : RemainingPorts k a c x := by
  refine ⟨prior.1,?_⟩
  rcases prior.2 with two | three | sevenZero | sevenOne
  · exact False.elim (notTwo two.1)
  · exact Or.inl three
  · exact Or.inr (Or.inl sevenZero)
  · exact Or.inr (Or.inr sevenOne)

#print axioms eighth_image54
#print axioms earlier_five
#print axioms eighth_bound
#print axioms eighth_image55
#print axioms seventh_image56
#print axioms small_reflected
#print axioms small_moving
#print axioms remaining_ports
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncoming

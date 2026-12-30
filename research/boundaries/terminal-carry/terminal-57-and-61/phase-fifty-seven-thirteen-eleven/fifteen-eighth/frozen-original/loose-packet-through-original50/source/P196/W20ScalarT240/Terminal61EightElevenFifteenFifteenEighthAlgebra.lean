import P196.W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessorAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenFifteenEighth
open Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selected (w delta t a : Nat) : Prop :=
  (w=2 ∧ delta=0 ∧ t=15) ∨
  (w=2 ∧ delta=1 ∧ t=16) ∨
  (w=3 ∧ delta=0 ∧ t=17 ∧ a=0)

theorem nine_seventh_preimage (y K R eta L : Nat)
    (hy : y=7 ∨ y=16) (hK : K≤1) (hR : R≤18)
    (heta : eta≤1) (hL : L≤1)
    (same_cut : K=(R+eta)/10)
    (image : 9=(R+(y+L)/10)%10+(y+K)%10) :
    (R=2 ∧ K=0) ∨ (R=11 ∧ K=1) := by
  have cases : K=0 ∨ K=1 := by omega
  rcases hy with rfl | rfl <;> rcases cases with rfl | rfl
  · have low : (7+L)/10=0 := by omega
    rw [low] at image
    exact Or.inl ⟨by omega,rfl⟩
  · have low : (7+L)/10=0 := by omega
    rw [low] at image
    exact Or.inr ⟨by omega,rfl⟩
  · have low : (16+L)/10=1 := by omega
    rw [low] at image
    exact Or.inl ⟨by omega,rfl⟩
  · have low : (16+L)/10=1 := by omega
    rw [low] at image
    exact Or.inr ⟨by omega,rfl⟩

theorem eighth54_image (j : Fin 3) (x p y R X kappa : Nat) :
    ((step 54 (source54 j x p y ++ [R,X]) kappa).take 8).getD 7 0=
      (X+(R+(y+(p+(x+low3 j)/10)/10)/10)/10)%10+
        (R+(X+kappa)/10)%10 := by
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases cases with hj | hj | hj
  · have equal : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have equal : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have equal : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem incoming_eighth_positive (R eta X L w : Nat)
    (source : R=2 ∨ R=11) (heta : eta≤1)
    (image : w=(X+L)%10+(R+eta)%10) : 1≤w := by
  have high : 1≤(R+eta)%10 := by
    rcases source with rfl | rfl <;> omega
  omega

theorem image56 (w delta : Nat) :
    ((step 55 [7,6,7,9,11,15,9,w] delta).take 8).getD 7 0=
      (w+1)%10+(w+delta)%10 := by
  rfl

theorem image57 (S beta : Nat) :
    ((step 56 [14,12,15,9,3,11,9,S] beta).take 7).getD 6 0=
      (S+1)%10+(9+(S+beta)/10)%10 := by
  rfl

theorem image58 (t a : Nat) :
    ((step 57 [8,9,5,13,5,1,t] a).take 7).getD 6 0=
      t%10+(t+a)%10 := by
  rfl

theorem image59 (U b : Nat) :
    ((step 58 [16,18,11,6,11,3,U] b).take 7).getD 6 0=
      U%10+(3+(U+b)/10)%10 := by
  rfl

theorem image60 (V c : Nat) :
    ((step 59 [15,16,11,8,8,5,V] c).take 7).getD 6 0=
      V%10+(V+c)%10 := by
  rfl

theorem image61 (W d : Nat) :
    ((step 60 [11,14,3,17,16,10,W] d).take 6).getD 5 0=
      (W+1)%10+(10+(W+d)/10)%10 := by
  rfl

theorem late_middle_bound (V c W d X E : Nat)
    (hc : c≤1) (hd : d≤1) (hE : E≤1)
    (middle_zero : V+c<10)
    (double : W=2*V+c)
    (last : X=(W+1)%10+(W+d)/10)
    (target_zero : X+E<10) : V≤8 := by
  by_cases small : V≤8
  · exact small
  · have vNine : V=9 := by omega
    have cZero : c=0 := by omega
    have wEighteen : W=18 := by omega
    have quotient : (18+d)/10=1 := by omega
    rw [wEighteen,quotient] at last
    have xTen : X=10 := by simpa using last
    omega

theorem late_seventh_values (t a U b V : Nat)
    (ht : 9≤t) (htop : t≤18) (ha : a≤1) (hb : b≤1)
    (source_one : (t+a)/10=1)
    (first : U=t%10+(t+a)%10)
    (middle : V=U%10+3+(U+b)/10) (bound : V≤8) :
    (t=10 ∨ t=11 ∨ t=12 ∨ t=15 ∨ t=16 ∨ t=17) ∧ (t=17 → a=0) := by
  have tLarge : 10≤t := by
    by_cases enough : 10≤t
    · exact enough
    · have tNine : t=9 := by omega
      have aOne : a=1 := by omega
      have uNine : U=9 := by
        rw [tNine,aOne] at first
        simpa using first
      rw [uNine] at middle
      omega
  have tDigit : t%10=t-10 := by omega
  have highDigit : (t+a)%10=t+a-10 := by omega
  rw [tDigit,highDigit] at first
  have uBound : U≤17 := by omega
  have quotients : (U+b)/10=0 ∨ (U+b)/10=1 := by omega
  rcases quotients with q | q
  · have small : U≤9 := by omega
    have digit : U%10=U := Nat.mod_eq_of_lt (by omega)
    rw [q,digit] at middle
    constructor
    · omega
    · intro h
      omega
  · have large : 9≤U := by omega
    by_cases edge : U=9
    · rw [q,edge] at middle
      omega
    · have digit : U%10=U-10 := by omega
      rw [q,digit] at middle
      constructor
      · omega
      · intro h
        omega

theorem incoming_eighth_values (w delta S beta t a : Nat)
    (positive : 1≤w) (hdelta : delta≤1) (hbeta : beta≤1)
    (source_zero : w+delta<10)
    (image56 : S=(w+1)%10+(w+delta)%10)
    (middle_zero : S+beta<10)
    (image57 : t=9+(S+1)%10)
    (late : t=10 ∨ t=11 ∨ t=12 ∨ t=15 ∨ t=16 ∨ t=17)
    (last_cut : t=17 → a=0) : Selected w delta t a := by
  have wSmall : w≤8 := by
    by_cases small : w≤8
    · exact small
    · have wNine : w=9 := by omega
      have deltaZero : delta=0 := by omega
      have sNine : S=9 := by
        rw [wNine,deltaZero] at image56
        simpa using image56
      rw [sNine] at image57
      omega
  have low : w+1<10 := by omega
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt source_zero] at image56
  have sSmall : S≤8 := by
    by_cases small : S≤8
    · exact small
    · have sNine : S=9 := by omega
      rw [sNine] at image57
      omega
  rw [Nat.mod_eq_of_lt (by omega : S+1<10)] at image57
  have possibilities : (w=2 ∧ delta=0 ∧ t=15) ∨
      (w=2 ∧ delta=1 ∧ t=16) ∨ (w=3 ∧ delta=0 ∧ t=17) := by omega
  rcases possibilities with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2,last_cut h.2.2⟩)

#print axioms nine_seventh_preimage
#print axioms eighth54_image
#print axioms incoming_eighth_positive
#print axioms image56
#print axioms image57
#print axioms image58
#print axioms image59
#print axioms image60
#print axioms image61
#print axioms late_middle_bound
#print axioms late_seventh_values
#print axioms incoming_eighth_values
end W20ScalarT240.Terminal61EightElevenFifteenFifteenEighth

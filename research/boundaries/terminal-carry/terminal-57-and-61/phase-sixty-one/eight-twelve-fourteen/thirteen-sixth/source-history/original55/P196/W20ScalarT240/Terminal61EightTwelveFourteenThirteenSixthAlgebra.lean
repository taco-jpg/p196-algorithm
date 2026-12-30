import P196.W20ScalarT240.Terminal61EightTwelveFourteenFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTailAlgebra

namespace W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def U (y e : Nat) : Nat := (y+1)%10+(y+e)%10
def V0 (u f : Nat) : Nat := u%10+(7+(u+f)/10)%10
def V1 (u f : Nat) : Nat := u%10+(8+(u+f)/10)%10
def W (v g : Nat) : Nat := v%10+(v+g)%10
def X0 (w h : Nat) : Nat := (w+1)%10+(17+(w+h)/10)%10
def X1 (w h : Nat) : Nat := (w+1)%10+(18+(w+h)/10)%10

theorem incoming60_image (t d : Nat) :
    ((step 60 [11,14,3,18,5,8,t] d).take 6).getD 5 0=
      t%10+(8+(t+d)/10)%10 := by
  rfl

theorem incoming60_lower (t d : Nat) (ht : t≤18) (hd : d≤1) :
    8≤t%10+(8+(t+d)/10)%10 := by
  have quotient : (t+d)/10≤1 := by omega
  have small : 8+(t+d)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem image61 (y e : Nat) :
    (step 61 [7,8,12,14,13,y] e).getD 5 0=U y e := by
  rfl

theorem image62_low (u f : Nat) :
    (step 62 [15,17,5,10,7,u] f).getD 5 0=V0 u f := by
  rfl

theorem image62_high (u f : Nat) :
    (step 62 [15,17,5,10,8,u] f).getD 5 0=V1 u f := by
  rfl

theorem image63_low (v g : Nat) :
    (step 63 [7,14,13,6,8,v] g).getD 5 0=W v g := by
  rfl

theorem image63_high (v g : Nat) :
    (step 63 [7,14,13,6,9,v] g).getD 5 0=W v g := by
  rfl

theorem image64_low (w h : Nat) :
    ((step 64 [15,9,7,13,17,w] h).take 5).getD 4 0=X0 w h := by
  rfl

theorem image64_high (w h : Nat) :
    ((step 64 [15,9,7,13,18,w] h).take 5).getD 4 0=X1 w h := by
  rfl

private theorem fin2_cases (b : Fin 2) : b=0 ∨ b=1 := by
  have values : b.val=0 ∨ b.val=1 := by omega
  rcases values with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem rows_low (b d : Fin 2) :
    Terminal61EightTwelveFourteenFifth.row62 13 0=[15,17,5,10,7] ∧
    Terminal61EightTwelveFourteenFifth.row63 13 0 b=[7,14,13,6,8] ∧
    Terminal61EightTwelveFourteenFifth.row64 13 0 b 1=[15,9,7,13,17] ∧
    Terminal61EightTwelveFourteenFifth.row65 13 0 b 1 d=[5,17,11,12] := by
  rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases d with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem rows_high (b d : Fin 2) :
    Terminal61EightTwelveFourteenFifth.row62 13 1=[15,17,5,10,8] ∧
    Terminal61EightTwelveFourteenFifth.row63 13 1 b=[7,14,13,6,9] ∧
    Terminal61EightTwelveFourteenFifth.row64 13 1 b 0=[15,9,7,13,18] ∧
    Terminal61EightTwelveFourteenFifth.row65 13 1 b 0 d=[5,17,11,13] := by
  rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases d with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem old_selected (a c r : Nat)
    (old : Terminal61EightTwelveFourteenFifth.Selected 13 a c r) :
    (a=0 ∧ c=1 ∧ r=12) ∨ (a=1 ∧ c=0 ∧ r=13) := by
  simp only [Terminal61EightTwelveFourteenFifth.Selected,List.mem_cons,
    Prod.mk.injEq,List.not_mem_nil,or_false] at old
  omega

def LowPort (y e f g u v w x : Nat) : Prop :=
  (y=8 ∧ u=17+e ∧ v=15+e ∧ w=10+2*e+g ∧ x=9+2*e+g) ∨
  (y=9 ∧ e=0 ∧ u=9 ∧ v=16+f ∧ w=12+2*f+g ∧ x=11+2*f+g)

theorem low_selected (y e f g h : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (lower : 8≤y) (source : (y+e)/10=0) :
    LowPort y e f g (U y e) (V0 (U y e) f)
      (W (V0 (U y e) f) g) (X0 (W (V0 (U y e) f) g) h) := by
  have ys : y=8 ∨ y=9 := by omega
  rcases ys with rfl | rfl
  · have small : 8+e<10 := by omega
    have ueq : U 8 e=17+e := by
      unfold U
      rw [Nat.mod_eq_of_lt small]
      omega
    have q : (17+e+f)/10=1 := by omega
    have rem : (17+e)%10=7+e := by omega
    have veq : V0 (U 8 e) f=15+e := by
      rw [ueq]
      unfold V0
      rw [q,rem]; omega
    have weq : W (V0 (U 8 e) f) g=10+2*e+g := by
      rw [veq]
      unfold W
      omega
    have xeq : X0 (W (V0 (U 8 e) f) g) h=9+2*e+g := by
      rw [weq]
      unfold X0
      omega
    exact Or.inl ⟨rfl,ueq,veq,weq,xeq⟩
  · have ez : e=0 := by omega
    subst e
    have ueq : U 9 0=9 := by rfl
    have q : (9+f)/10=f := by omega
    have veq : V0 (U 9 0) f=16+f := by
      rw [ueq]
      unfold V0
      rw [q]
      omega
    have weq : W (V0 (U 9 0) f) g=12+2*f+g := by
      rw [veq]
      unfold W
      omega
    have xeq : X0 (W (V0 (U 9 0) f) g) h=11+2*f+g := by
      rw [weq]
      unfold X0
      omega
    exact Or.inr ⟨rfl,rfl,ueq,veq,weq,xeq⟩

theorem low_bounds (y e f g u v w x h : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (port : LowPort y e f g u v w x) :
    (y=8 ∨ y=9) ∧ 10≤w ∧ w≤15 ∧
      (w+h)/10=1 ∧ 9≤x ∧ x≤14 := by
  rcases port with p | p <;> rcases p with ⟨hy,rest⟩ <;> omega

private theorem V1_inverse (u f g : Nat)
    (hu : u≤18) (hf : f≤1) (hg : g≤1)
    (gate : (V1 u f+g)/10=0) : u=0 ∨ u=1 ∨ u=10 := by
  have upper : V1 u f≤9 := by omega
  by_cases low : u≤8
  · have quotient : (u+f)/10=0 := by omega
    have rem : u%10=u := Nat.mod_eq_of_lt (by omega)
    have value : V1 u f=u+8 := by
      unfold V1
      rw [quotient,rem]
    rw [value] at upper
    omega
  · by_cases nine : u=9
    · subst u
      have quotient : (9+f)/10≤1 := by omega
      have small : 8+(9+f)/10<10 := by omega
      unfold V1 at upper
      rw [Nat.mod_eq_of_lt small] at upper
      omega
    · have lower : 10≤u := by omega
      have quotient : (u+f)/10=1 := by omega
      have rem : u%10=u-10 := by omega
      have value : V1 u f=u-1 := by
        unfold V1
        rw [quotient,rem]
        omega
      rw [value] at upper
      exact Or.inr (Or.inr (by omega))

private theorem U_high_inverse (y e : Nat)
    (hy : y≤18) (he : e≤1) (gate : (y+e)/10=1)
    (image : U y e=0 ∨ U y e=1 ∨ U y e=10) :
    (y=9 ∧ e=1) ∨ (y=10 ∧ e=0) ∨ (y=14 ∧ e=1) := by
  have lower : 9≤y := by omega
  by_cases nine : y=9
  · exact Or.inl ⟨nine,by omega⟩
  · have lowerTen : 10≤y := by omega
    have rem1 : (y+1)%10=y-9 := by omega
    have rem2 : (y+e)%10=y+e-10 := by omega
    have value : U y e=2*y+e-19 := by
      unfold U
      rw [rem1,rem2]
      omega
    rw [value] at image
    omega

def HighPort (y e g u v : Nat) : Prop :=
  (y=9 ∧ e=1 ∧ u=0 ∧ v=8) ∨
  (y=10 ∧ e=0 ∧ g=0 ∧ u=1 ∧ v=9) ∨
  (y=14 ∧ e=1 ∧ g=0 ∧ u=10 ∧ v=9)

theorem high_selected (y e f g : Nat)
    (hy : y≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (source : (y+e)/10=1)
    (middle : (V1 (U y e) f+g)/10=0) :
    HighPort y e g (U y e) (V1 (U y e) f) := by
  have ub : U y e≤18 := by
    have first := Nat.mod_lt (y+1) (by decide : 0<10)
    have second := Nat.mod_lt (y+e) (by decide : 0<10)
    unfold U
    omega
  have inverse := V1_inverse (U y e) f g ub hf hg middle
  have sourceChoices := U_high_inverse y e hy he source inverse
  rcases sourceChoices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have ueq : U 9 1=0 := by rfl
    have veq : V1 (U 9 1) f=8 := by rw [ueq]; unfold V1; omega
    exact Or.inl ⟨rfl,rfl,ueq,veq⟩
  · have ueq : U 10 0=1 := by rfl
    have veq : V1 (U 10 0) f=9 := by rw [ueq]; unfold V1; omega
    have gz : g=0 := by rw [veq] at middle; omega
    exact Or.inr (Or.inl ⟨rfl,rfl,gz,ueq,veq⟩)
  · have ueq : U 14 1=10 := by rfl
    have veq : V1 (U 14 1) f=9 := by rw [ueq]; unfold V1; omega
    have gz : g=0 := by rw [veq] at middle; omega
    exact Or.inr (Or.inr ⟨rfl,rfl,gz,ueq,veq⟩)

theorem high_bounds (y e g u v h : Nat)
    (hg : g≤1) (hh : h≤1) (port : HighPort y e g u v) :
    (y=9 ∨ y=10 ∨ y=14) ∧
      16≤W v g ∧ W v g≤18 ∧ (W v g+h)/10=1 ∧ X1 (W v g) h=W v g := by
  have values : (v=8 ∧ g≤1) ∨ (v=9 ∧ g=0) := by
    rcases port with p | p | p <;> omega
  have ys : y=9 ∨ y=10 ∨ y=14 := by
    rcases port with p | p | p <;> omega
  have wb : 16≤W v g ∧ W v g≤18 := by
    rcases values with ⟨rfl,hg'⟩ | ⟨rfl,rfl⟩
    · unfold W; omega
    · decide
  have quotient : (W v g+h)/10=1 := by omega
  have value : X1 (W v g) h=W v g := by
    unfold X1
    rw [quotient]
    omega
  exact ⟨ys,wb.1,wb.2,quotient,value⟩

theorem low_zero65 (x l : Nat) (hx : 9≤x) (hl : l≤1)
    (gate : (x+l)/10=0) : x=9 ∧ l=0 := by omega

theorem low_nine_source (y e f g u v w x : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (port : LowPort y e f g u v w x) (nine : x=9) :
    y=8 ∧ e=0 ∧ g=0 ∧ u=17 ∧ v=15 ∧ w=10 := by
  rcases port with p | p <;> omega

theorem tail_sixty_eight (k a f g : Nat) (hf : f≤1)
    (hg : g=1) (ports : (k=3 ∧ a=0) ∨ (k=7 ∧ a=1)) :
    Terminal57FiveSeventeenFifthSeventeenTail.W
      (Terminal57FiveSeventeenFifthSeventeenTail.V
        (Terminal57FiveSeventeenFifthSeventeenTail.R k a) f) g=8 := by
  subst g
  rcases ports with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have quotient : (7+f)/10=0 := by omega
    change Terminal57FiveSeventeenFifthSeventeenTail.W
      (Terminal57FiveSeventeenFifthSeventeenTail.V 7 f) 1=8
    unfold Terminal57FiveSeventeenFifthSeventeenTail.V
    rw [quotient]; rfl
  · have quotient : (16+f)/10=1 := by omega
    change Terminal57FiveSeventeenFifthSeventeenTail.W
      (Terminal57FiveSeventeenFifthSeventeenTail.V 16 f) 1=8
    unfold Terminal57FiveSeventeenFifthSeventeenTail.V
    rw [quotient]; rfl

#print axioms tail_sixty_eight
#print axioms incoming60_image
#print axioms incoming60_lower
#print axioms image61
#print axioms image62_low
#print axioms image62_high
#print axioms image63_low
#print axioms image63_high
#print axioms image64_low
#print axioms image64_high
#print axioms rows_low
#print axioms rows_high
#print axioms old_selected
#print axioms low_selected
#print axioms low_bounds
#print axioms high_selected
#print axioms high_bounds
#print axioms low_zero65
#print axioms low_nine_source
end W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixth

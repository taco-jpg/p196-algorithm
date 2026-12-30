import P196.W20ScalarT240.Terminal61EightTwelveFourteenFifthAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTail
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def R (k a : Nat) : Nat := (k+1)%10+(k+a)%10
def V (r b : Nat) : Nat := (r+1)%10+(15+(r+b)/10)%10
def W (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def X (w d : Nat) : Nat := w%10+(5+(w+d)/10)%10

def Ports (k a c x : Nat) : Prop :=
  c=1 ∧
    ((k=2 ∧ a=1 ∧ x=11) ∨
     (k=3 ∧ a=0 ∧ x=13) ∨
     (k=7 ∧ a=0 ∧ x=11) ∨
     (k=7 ∧ a=1 ∧ x=13))

theorem image57 (k a : Nat) :
    (step 57 [8,9,5,17,17,k] a).getD 5 0=R k a := by
  rfl

theorem image58 (r b : Nat) :
    (step 58 [16,18,11,15,15,r] b).getD 5 0=V r b := by
  rfl

theorem image59 (v c : Nat) :
    (step 59 [15,16,11,8,12,v] c).getD 5 0=W v c := by
  rfl

theorem image60 (w d : Nat) :
    ((step 60 [11,14,3,18,5,w] d).take 5).getD 4 0=X w d := by
  rfl

theorem row58_seventeen_zero (x : Fin 19) (a : Fin 2)
    (hx : x.val=17) (ha : a.val=0) :
    Terminal57FiveHighFifth.row58 17 x a=[16,18,11,15,15] := by
  have xx : x=⟨17,by decide⟩ := Fin.ext hx
  have aa : a=⟨0,by decide⟩ := Fin.ext ha
  subst x
  subst a
  rfl

theorem incoming_fifteen (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : X w d=15) : w=9 ∧ d=1 := by
  have quotient : (w+d)/10≤1 := by omega
  have inner : (5+(w+d)/10)%10=5+(w+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  unfold X at image
  rw [inner] at image
  omega

theorem selected_fifteen_inlet (x a c r : Nat)
    (selected : Terminal61EightTwelveFourteenFifth.Selected x a c r)
    (hx : x=15) : a=1 := by
  simp only [Terminal61EightTwelveFourteenFifth.Selected,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,
    List.not_mem_nil,or_false] at selected
  omega

theorem selected_remaining (x a c r : Nat)
    (selected : Terminal61EightTwelveFourteenFifth.Selected x a c r)
    (notFifteen : x≠15) : x=11 ∨ x=13 := by
  have values := (Terminal61EightTwelveFourteenFifth.selected_values _ _ _ _ selected).1
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at values
  omega

theorem r_bound (k a : Nat) : R k a≤18 := by
  have low := Nat.mod_lt (k+1) (by decide : 0<10)
  have high := Nat.mod_lt (k+a) (by decide : 0<10)
  unfold R
  omega

theorem v_normalized (r b : Nat) (hr : r≤18) (hb : b≤1) :
    V r b=(r+1)%10+5+(r+b)/10 := by
  have quotient : (r+b)/10≤1 := by omega
  have image : (15+(r+b)/10)%10=5+(r+b)/10 := by omega
  unfold V
  rw [image]
  omega

theorem v_bound (r b : Nat) (hr : r≤18) (hb : b≤1) :
    V r b≤15 := by
  rw [v_normalized r b hr hb]
  have low := Nat.mod_lt (r+1) (by decide : 0<10)
  have quotient : (r+b)/10≤1 := by omega
  omega

private theorem last_small (w d : Nat) (hw : w≤12) (hd : d≤1)
    (target : X w d=11 ∨ X w d=13) : w=6 ∨ w=8 := by
  have quotient : (w+d)/10≤1 := by omega
  have inner : (5+(w+d)/10)%10=5+(w+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  unfold X at target
  rw [inner] at target
  have quotientCases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases quotientCases with zero | one
  · have small : w<10 := by omega
    have remainder : w%10=w := Nat.mod_eq_of_lt small
    rw [zero,remainder] at target
    omega
  · by_cases small : w<10
    · have remainder : w%10=w := Nat.mod_eq_of_lt small
      rw [one,remainder] at target
      omega
    · have remainder : w%10=w-10 := by omega
      rw [one,remainder] at target
      omega

theorem middle_inverse (v c d : Nat) (hv : v≤15) (hc : c≤1) (hd : d≤1)
    (gate : (v+c)/10=1)
    (target : X (W v c) d=11 ∨ X (W v c) d=13) :
    (v=12 ∧ c=1 ∧ W v c=6 ∧ X (W v c) d=11) ∨
    (v=13 ∧ c=1 ∧ W v c=8 ∧ X (W v c) d=13) := by
  have lower : 9≤v := by omega
  by_cases nine : v=9
  · have c1 : c=1 := by omega
    have w0 : W v c=0 := by simp only [nine,c1,W]
    rw [w0] at target
    have x5 : X 0 d=5 := by
      have q : d/10=0 := by omega
      simp only [X,Nat.zero_mod,Nat.zero_add,q]
    rw [x5] at target
    omega
  · have large : 10≤v := by omega
    have low : (v+1)%10=v-9 := by omega
    have high : (v+c)%10=v+c-10 := by omega
    have wEq : W v c=2*v+c-19 := by
      unfold W
      rw [low,high]
      omega
    have wb : W v c≤12 := by omega
    have wCases := last_small (W v c) d wb hd target
    rcases wCases with w6 | w8
    · have v12 : v=12 := by omega
      have c1 : c=1 := by omega
      have x11 : X (W v c) d=11 := by
        rw [w6]
        unfold X
        omega
      exact Or.inl ⟨v12,c1,w6,x11⟩
    · have v13 : v=13 := by omega
      have c1 : c=1 := by omega
      have x13 : X (W v c) d=13 := by
        rw [w8]
        unfold X
        omega
      exact Or.inr ⟨v13,c1,w8,x13⟩

theorem shifted_inverse (r b : Nat) (hr : r≤18) (hb : b≤1)
    (target : V r b=12 ∨ V r b=13) :
    (V r b=12 ∧ (r=6 ∨ r=15)) ∨
    (V r b=13 ∧ (r=7 ∨ r=16)) := by
  have image := v_normalized r b hr hb
  by_cases small : r≤8
  · have low : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
    have quotient : (r+b)/10=0 := by omega
    rw [low,quotient] at image
    rcases target with twelve | thirteen
    · exact Or.inl ⟨twelve,Or.inl (by omega)⟩
    · exact Or.inr ⟨thirteen,Or.inl (by omega)⟩
  · by_cases nine : r=9
    · have low : (r+1)%10=0 := by omega
      have quotient : (r+b)/10≤1 := by omega
      rw [low] at image
      rcases target with twelve | thirteen <;> omega
    · have large : 10≤r := by omega
      have low : (r+1)%10=r-9 := by omega
      have quotient : (r+b)/10=1 := by omega
      rw [low,quotient] at image
      rcases target with twelve | thirteen
      · exact Or.inl ⟨twelve,Or.inr (by omega)⟩
      · exact Or.inr ⟨thirteen,Or.inr (by omega)⟩

theorem source_inverse (k a : Nat) (ha : a≤1)
    (gate : (k+a)/10=0)
    (target : R k a=6 ∨ R k a=7 ∨ R k a=15 ∨ R k a=16) :
    (k=2 ∧ a=1 ∧ R k a=6) ∨
    (k=3 ∧ a=0 ∧ R k a=7) ∨
    (k=7 ∧ a=0 ∧ R k a=15) ∨
    (k=7 ∧ a=1 ∧ R k a=16) := by
  have small : k+a<10 := by omega
  have high : (k+a)%10=k+a := Nat.mod_eq_of_lt small
  have lowBound : k≤9 := by omega
  by_cases nine : k=9
  · have a0 : a=0 := by omega
    have r9 : R k a=9 := by simp only [nine,a0,R]
    rw [r9] at target
    omega
  · have low : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    have image : R k a=2*k+1+a := by
      unfold R
      rw [low,high]
      omega
    rcases target with r6 | r7 | r15 | r16
    · exact Or.inl ⟨by omega,by omega,r6⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,r7⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,r15⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,r16⟩))

theorem tail_ports (k a b c d : Nat) (ha : a≤1) (hb : b≤1)
    (hc : c≤1) (hd : d≤1) (source : (k+a)/10=0)
    (middle : (V (R k a) b+c)/10=1)
    (target : X (W (V (R k a) b) c) d=11 ∨
      X (W (V (R k a) b) c) d=13) :
    Ports k a c (X (W (V (R k a) b) c) d) := by
  have rb := r_bound k a
  have vb := v_bound (R k a) b rb hb
  have mid := middle_inverse (V (R k a) b) c d vb hc hd middle target
  have vCases : V (R k a) b=12 ∨ V (R k a) b=13 := by
    rcases mid with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have shift := shifted_inverse (R k a) b rb hb vCases
  have rCases : R k a=6 ∨ R k a=7 ∨ R k a=15 ∨ R k a=16 := by
    rcases shift with ⟨_,h | h⟩ | ⟨_,h | h⟩ <;> omega
  have src := source_inverse k a ha source rCases
  unfold Ports
  rcases mid with h | h
  · have r : R k a=6 ∨ R k a=15 := by
      rcases shift with ⟨_,r⟩ | ⟨v13,_⟩
      · exact r
      · omega
    rcases src with src | src | src | src
    · exact ⟨h.2.1,Or.inl ⟨src.1,src.2.1,h.2.2.2⟩⟩
    · omega
    · exact ⟨h.2.1,Or.inr (Or.inr (Or.inl ⟨src.1,src.2.1,h.2.2.2⟩))⟩
    · omega
  · have r : R k a=7 ∨ R k a=16 := by
      rcases shift with ⟨v12,_⟩ | ⟨_,r⟩
      · omega
      · exact r
    rcases src with src | src | src | src
    · omega
    · exact ⟨h.2.1,Or.inr (Or.inl ⟨src.1,src.2.1,h.2.2.2⟩)⟩
    · omega
    · exact ⟨h.2.1,Or.inr (Or.inr (Or.inr ⟨src.1,src.2.1,h.2.2.2⟩))⟩

theorem earlier_seventh (r alpha s beta k : Nat)
    (halpha : alpha≤1) (hs : s≤18) (hbeta : beta≤1)
    (source : (r+alpha)/10=0)
    (image : s=Terminal55SevenSeventh.seventh56 9 r alpha)
    (cut56 : (s+beta)/10=1) (reflected : k=s%10)
    (values : k=2 ∨ k=3 ∨ k=7) :
    (r=5 ∧ alpha=1 ∧ s=12 ∧ k=2) ∨
    (r=6 ∧ alpha=0 ∧ s=13 ∧ k=3) ∨
    (r=8 ∧ alpha=0 ∧ s=17 ∧ k=7) := by
  have small : r+alpha<10 := by omega
  have high : (r+alpha)%10=r+alpha := Nat.mod_eq_of_lt small
  have rb : r≤9 := by omega
  have sLarge : 10≤s := by omega
  have sr : s=k+10 := by omega
  have notNine : r≠9 := by
    intro h
    have a0 : alpha=0 := by omega
    have s9 : s=9 := by
      simpa only [h,a0,Terminal55SevenSeventh.seventh56] using image
    omega
  have low : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
  have seq : s=2*r+1+alpha := by
    change s=(r+1)%10+(r+alpha)%10 at image
    rw [low,high] at image
    omega
  rcases values with k2 | k3 | k7
  · exact Or.inl ⟨by omega,by omega,by omega,k2⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,k3⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,k7⟩)

#print axioms image57
#print axioms image58
#print axioms image59
#print axioms image60
#print axioms row58_seventeen_zero
#print axioms incoming_fifteen
#print axioms selected_fifteen_inlet
#print axioms selected_remaining
#print axioms tail_ports
#print axioms earlier_seventh
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTail

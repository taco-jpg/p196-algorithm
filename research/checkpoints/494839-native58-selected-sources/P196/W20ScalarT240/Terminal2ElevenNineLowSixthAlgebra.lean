import P196.W20ScalarT240.Terminal2ElevenNineFifthAlgebra
import P196.W20ScalarT240.Terminal5TenSixLowFifthAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (z t e : Nat) : Nat := t%10+(z+(t+e)/10)
def y4 (x f : Nat) : Nat := (x+1)%10+(x+f)%10
def r5 (k y g : Nat) : Nat := (y+k/10)%10+(k+(y+g)/10)%10

theorem image2_six (z t e : Nat) (hz : z=1 ∨ z=5)
    (ht : t≤18) (he : e≤1) :
    step 2 [3,9,11,9,z,t] e=[9,13,1,1,z+10,x3 z t e] := by
  have quotient : (t+e)/10=0 ∨ (t+e)/10=1 := by omega
  change [9,
    9+(3+(9+(11+(9+(z+(t+e)/10)/10)/10)/10)/10)%10,
    1+(9+(11+(9+(z+(t+e)/10)/10)/10)/10)%10,
    0+(11+(9+(z+(t+e)/10)/10)/10)%10,
    (z+1)%10+(9+(z+(t+e)/10)/10)%10,
    (t+(z+1)/10)%10+(z+(t+e)/10)%10]
      =[9,13,1,1,z+10,x3 z t e]
  rcases hz with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    simp only [hq,x3] <;> rfl

theorem image3_six (z x a f : Nat) (hz : z=1 ∨ z=5)
    (ha : a≤1) (gate : (x+f)/10=a) :
    step 3 [9,13,1,1,z+10,x] f=[0,7,3,3,2*z+a,y4 x f] := by
  have aa : a=0 ∨ a=1 := by omega
  change [0+(9+(13+(1+(1+(z+10+(x+f)/10)/10)/10)/10)/10)%10,
    4+(13+(1+(1+(z+10+(x+f)/10)/10)/10)/10)%10,
    2+(1+(1+(z+10+(x+f)/10)/10)/10)%10,
    1+(1+(z+10+(x+f)/10)/10)%10,
    (z+10)%10+(z+10+(x+f)/10)%10,
    (x+(z+10)/10)%10+(x+f)%10]
      =[0,7,3,3,2*z+a,y4 x f]
  rcases hz with rfl | rfl <;>
    rcases aa with rfl | rfl <;>
    simp only [gate,y4] <;> rfl

theorem image4_six (k y g : Nat) (hk : k=2 ∨ k=11)
    (hy : y≤18) (hg : g≤1) :
    step 4 [0,7,3,3,k,y] g=[7,10,6,5,r5 k y g] := by
  have quotient : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  change [7+(0+(7+(3+(3+(k+(y+g)/10)/10)/10)/10)/10)%10,
    3+(7+(3+(3+(k+(y+g)/10)/10)/10)/10)%10,
    3+(3+(3+(k+(y+g)/10)/10)/10)%10,
    k%10+(3+(k+(y+g)/10)/10)%10,
    (y+k/10)%10+(k+(y+g)/10)%10]=[7,10,6,5,r5 k y g]
  rcases hk with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    simp only [hq,r5] <;> rfl

theorem y4_bound (x f : Nat) : y4 x f≤18 := by
  unfold y4
  omega

theorem source_inverse (t e k : Nat) (ht : t≤18) (he : e≤1)
    (value : t%10+(t+e)/10=k) :
    (t=k ∧ (t+e)/10=0) ∨
    (t+1=k+10 ∧ (t+e)/10=1) ∨
    (t=9 ∧ e=1 ∧ k=10) := by
  by_cases small : t<10
  · have remainder : t%10=t := Nat.mod_eq_of_lt small
    rw [remainder] at value
    by_cases zero : (t+e)/10=0
    · exact Or.inl ⟨by omega,zero⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  · have quotient : (t+e)/10=1 := by omega
    have remainder : t%10=t-10 := by omega
    rw [quotient,remainder] at value
    exact Or.inr (Or.inl ⟨by omega,quotient⟩)

private theorem r5_two (y g : Nat) (hy : y≤18) (hg : g≤1) :
    r5 2 y g=y%10+2+(y+g)/10 := by
  have digit : (2+(y+g)/10)%10=2+(y+g)/10 :=
    Nat.mod_eq_of_lt (by omega)
  change y%10+(2+(y+g)/10)%10=y%10+2+(y+g)/10
  rw [digit]
  omega

private theorem r5_eleven (y g : Nat) (hy : y≤18) (hg : g≤1) :
    r5 11 y g=(y+1)%10+1+(y+g)/10 := by
  have quotient : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  rcases quotient with hq | hq <;>
    simp only [r5,hq] <;> omega

theorem middle_one (x f g : Nat) (hx : 1≤x)
    (hf : f≤1) (hg : g≤1) (gate : (x+f)/10=0)
    (values : r5 2 (y4 x f) g=4 ∨ r5 2 (y4 x f) g=8) :
    (x=5 ∧ f=0 ∧ y4 x f=11 ∧ r5 2 (y4 x f) g=4 ∧
      (y4 x f+g)/10=1) ∨
    (x=2 ∧ f=1 ∧ y4 x f=6 ∧ r5 2 (y4 x f) g=8 ∧
      (y4 x f+g)/10=0) ∨
    (x=7 ∧ f=0 ∧ y4 x f=15 ∧ r5 2 (y4 x f) g=8 ∧
      (y4 x f+g)/10=1) := by
  let y := y4 x f
  let r := r5 2 y g
  change r=4 ∨ r=8 at values
  change (x=5 ∧ f=0 ∧ y=11 ∧ r=4 ∧ (y+g)/10=1) ∨
    (x=2 ∧ f=1 ∧ y=6 ∧ r=8 ∧ (y+g)/10=0) ∨
    (x=7 ∧ f=0 ∧ y=15 ∧ r=8 ∧ (y+g)/10=1)
  have yb : y≤18 := y4_bound x f
  have rlinear : r=y%10+2+(y+g)/10 := r5_two y g yb hg
  have xb : x≤9 := by omega
  by_cases nine : x=9
  · have fzero : f=0 := by omega
    have yy : y=9 := by simp only [y,y4,nine,fzero] <;> rfl
    rw [yy] at rlinear
    omega
  have xsmall : x≤8 := by omega
  have ylinear : y=2*x+1+f := by dsimp [y,y4]; omega
  have qs : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  rcases qs with qzero | qone
  · have remainder : y%10=y := Nat.mod_eq_of_lt (by omega)
    rw [remainder,qzero] at rlinear
    omega
  · rw [qone] at rlinear
    by_cases ynine : y=9
    · rw [ynine] at rlinear
      omega
    have ten : 10≤y := by omega
    have remainder : y%10=y-10 := by omega
    rw [remainder] at rlinear
    omega

theorem middle_five (x f g : Nat) (hx : x≤15)
    (hf : f≤1) (hg : g≤1) (gate : (x+f)/10=1)
    (values : r5 11 (y4 x f) g=4 ∨ r5 11 (y4 x f) g=8) :
    (x=10 ∧ f=1 ∧ y4 x f=2 ∧ r5 11 (y4 x f) g=4 ∧
      (y4 x f+g)/10=0) ∨
    (x=15 ∧ f=0 ∧ y4 x f=11 ∧ r5 11 (y4 x f) g=4 ∧
      (y4 x f+g)/10=1) ∨
    (x=12 ∧ f=1 ∧ y4 x f=6 ∧ r5 11 (y4 x f) g=8 ∧
      (y4 x f+g)/10=0) := by
  let y := y4 x f
  let r := r5 11 y g
  change r=4 ∨ r=8 at values
  change (x=10 ∧ f=1 ∧ y=2 ∧ r=4 ∧ (y+g)/10=0) ∨
    (x=15 ∧ f=0 ∧ y=11 ∧ r=4 ∧ (y+g)/10=1) ∨
    (x=12 ∧ f=1 ∧ y=6 ∧ r=8 ∧ (y+g)/10=0)
  have yb : y≤18 := y4_bound x f
  have rlinear : r=(y+1)%10+1+(y+g)/10 := r5_eleven y g yb hg
  have xlow : 9≤x := by omega
  by_cases nine : x=9
  · have fone : f=1 := by omega
    have yy : y=0 := by simp only [y,y4,nine,fone] <;> rfl
    rw [yy] at rlinear
    omega
  have xten : 10≤x := by omega
  have ylinear : y+19=2*x+f := by dsimp [y,y4]; omega
  have yupper : y≤12 := by omega
  have qs : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  rcases qs with qzero | qone
  · rw [qzero] at rlinear
    by_cases ynine : y=9
    · rw [ynine] at rlinear
      omega
    have remainder : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    rw [remainder] at rlinear
    omega
  · rw [qone] at rlinear
    by_cases ynine : y=9
    · rw [ynine] at rlinear
      omega
    have ten : 10≤y := by omega
    have remainder : (y+1)%10=y-9 := by omega
    rw [remainder] at rlinear
    omega

theorem x3_bounds (z t e : Nat) (ht : t≤18) (he : e≤1) :
    z≤x3 z t e ∧ x3 z t e≤z+10 := by
  unfold x3
  omega

theorem source_x_inverse (z t e k : Nat) (ht : t≤18) (he : e≤1)
    (value : x3 z t e=z+k) :
    (t=k ∧ (t+e)/10=0) ∨
    (t+1=k+10 ∧ (t+e)/10=1) ∨
    (t=9 ∧ e=1 ∧ k=10) := by
  apply source_inverse t e k ht he
  unfold x3 at value
  omega

def Port (z t e a2 a3 f a4 x y r l5 : Nat) : Prop :=
  (z=1 ∧ a3=0 ∧ ((t=4 ∧ a2=0) ∨ (t=13 ∧ a2=1)) ∧
    f=0 ∧ a4=1 ∧ x=5 ∧ y=11 ∧ r=4 ∧ l5=0) ∨
  (z=1 ∧ a3=0 ∧ ((t=1 ∧ a2=0) ∨ (t=10 ∧ a2=1)) ∧
    f=1 ∧ a4=0 ∧ x=2 ∧ y=6 ∧ r=8 ∧ l5=1) ∨
  (z=1 ∧ a3=0 ∧ ((t=6 ∧ a2=0) ∨ (t=15 ∧ a2=1)) ∧
    f=0 ∧ a4=1 ∧ x=7 ∧ y=15 ∧ r=8 ∧ l5=1) ∨
  (z=5 ∧ a3=1 ∧ ((t=5 ∧ a2=0) ∨ (t=14 ∧ a2=1)) ∧
    f=1 ∧ a4=0 ∧ x=10 ∧ y=2 ∧ r=4 ∧ l5=0) ∨
  (z=5 ∧ a3=1 ∧ t=9 ∧ e=1 ∧ a2=1 ∧
    f=0 ∧ a4=1 ∧ x=15 ∧ y=11 ∧ r=4 ∧ l5=0) ∨
  (z=5 ∧ a3=1 ∧ ((t=7 ∧ a2=0) ∨ (t=16 ∧ a2=1)) ∧
    f=1 ∧ a4=0 ∧ x=12 ∧ y=6 ∧ r=8 ∧ l5=1)

theorem selected (z t e a2 a3 f a4 g l5 : Nat)
    (old : (z=1 ∧ a3=0) ∨ (z=5 ∧ a3=1))
    (ht : t≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (link2 : a2=(t+e)/10)
    (link3 : a3=(x3 z t e+f)/10)
    (link4 : a4=(y4 (x3 z t e) f+g)/10)
    (port : Terminal5TenSixLowFifth.SourcePort
      (r5 (2*z+a3) (y4 (x3 z t e) f) g) l5) :
    Port z t e a2 a3 f a4 (x3 z t e) (y4 (x3 z t e) f)
      (r5 (2*z+a3) (y4 (x3 z t e) f) g) l5 := by

  unfold Terminal5TenSixLowFifth.SourcePort at port
  have pair (k : Nat) (hk : k≤8) (value : x3 z t e=z+k) :
      (t=k ∧ a2=0) ∨ (t+1=k+10 ∧ a2=1) := by
    rcases source_x_inverse z t e k ht he value with h | h | h
    · exact Or.inl ⟨h.1,link2.trans h.2⟩
    · exact Or.inr ⟨h.1,link2.trans h.2⟩
    · omega
  rcases old with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change Port 1 t e a2 0 f a4 (x3 1 t e) (y4 (x3 1 t e) f)
      (r5 2 (y4 (x3 1 t e) f) g) l5
    change (r5 2 (y4 (x3 1 t e) f) g=4 ∧ l5=0) ∨
      (r5 2 (y4 (x3 1 t e) f) g=8 ∧ l5=1) at port
    have low4 (hr : r5 2 (y4 (x3 1 t e) f) g=4) : l5=0 := by
      rcases port with h | h
      · exact h.2
      · have bad : (4 : Nat)=8 := hr.symm.trans h.1
        cases bad
    have low8 (hr : r5 2 (y4 (x3 1 t e) f) g=8) : l5=1 := by
      rcases port with h | h
      · have bad : (8 : Nat)=4 := hr.symm.trans h.1
        cases bad
      · exact h.2
    have xb := x3_bounds 1 t e ht he
    have values : r5 2 (y4 (x3 1 t e) f) g=4 ∨
        r5 2 (y4 (x3 1 t e) f) g=8 := port.elim
          (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have picked := middle_one (x3 1 t e) f g xb.1 hf hg link3.symm values
    rcases picked with ⟨hx,hf0,hy,hr,hg1⟩ | ⟨hx,hf1,hy,hr,hg0⟩ |
      ⟨hx,hf0,hy,hr,hg1⟩
    · have inverse := pair 4 (by decide) hx
      have source : (t=4 ∧ a2=0) ∨ (t=13 ∧ a2=1) := by
        rcases inverse with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega,h.2⟩
      unfold Port
      exact Or.inl ⟨rfl,rfl,source,hf0,link4.trans hg1,hx,hy,hr,low4 hr⟩
    · have inverse := pair 1 (by decide) hx
      have source : (t=1 ∧ a2=0) ∨ (t=10 ∧ a2=1) := by
        rcases inverse with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega,h.2⟩
      unfold Port
      exact Or.inr (Or.inl ⟨rfl,rfl,source,hf1,link4.trans hg0,hx,hy,hr,low8 hr⟩)
    · have inverse := pair 6 (by decide) hx
      have source : (t=6 ∧ a2=0) ∨ (t=15 ∧ a2=1) := by
        rcases inverse with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega,h.2⟩
      unfold Port
      exact Or.inr (Or.inr (Or.inl
        ⟨rfl,rfl,source,hf0,link4.trans hg1,hx,hy,hr,low8 hr⟩))
  · change Port 5 t e a2 1 f a4 (x3 5 t e) (y4 (x3 5 t e) f)
      (r5 11 (y4 (x3 5 t e) f) g) l5
    change (r5 11 (y4 (x3 5 t e) f) g=4 ∧ l5=0) ∨
      (r5 11 (y4 (x3 5 t e) f) g=8 ∧ l5=1) at port
    have low4 (hr : r5 11 (y4 (x3 5 t e) f) g=4) : l5=0 := by
      rcases port with h | h
      · exact h.2
      · have bad : (4 : Nat)=8 := hr.symm.trans h.1
        cases bad
    have low8 (hr : r5 11 (y4 (x3 5 t e) f) g=8) : l5=1 := by
      rcases port with h | h
      · have bad : (8 : Nat)=4 := hr.symm.trans h.1
        cases bad
      · exact h.2
    have xb := x3_bounds 5 t e ht he
    have values : r5 11 (y4 (x3 5 t e) f) g=4 ∨
        r5 11 (y4 (x3 5 t e) f) g=8 := port.elim
          (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have picked := middle_five (x3 5 t e) f g xb.2 hf hg link3.symm values
    rcases picked with ⟨hx,hf1,hy,hr,hg0⟩ | ⟨hx,hf0,hy,hr,hg1⟩ |
      ⟨hx,hf1,hy,hr,hg0⟩
    · have inverse := pair 5 (by decide) hx
      have source : (t=5 ∧ a2=0) ∨ (t=14 ∧ a2=1) := by
        rcases inverse with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega,h.2⟩
      unfold Port
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl,rfl,source,hf1,link4.trans hg0,hx,hy,hr,low4 hr⟩)))
    · have inverse := source_x_inverse 5 t e 10 ht he hx
      have source : t=9 ∧ e=1 ∧ a2=1 := by
        rcases inverse with h | h | h
        · have equal := h.1
          have zero := h.2
          omega
        · have equal := h.1
          omega
        · exact ⟨h.1,h.2.1,by omega⟩
      unfold Port
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl,rfl,source.1,source.2.1,source.2.2,hf0,
          link4.trans hg1,hx,hy,hr,low4 hr⟩))))
    · have inverse := pair 7 (by decide) hx
      have source : (t=7 ∧ a2=0) ∨ (t=16 ∧ a2=1) := by
        rcases inverse with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega,h.2⟩
      unfold Port
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl,rfl,source,hf1,link4.trans hg0,hx,hy,hr,low8 hr⟩))))

theorem port_values (z t e a2 a3 f a4 x y r l5 : Nat)
    (port : Port z t e a2 a3 f a4 x y r l5) :
    z∈[1,5] ∧ t∈[1,4,5,6,7,9,10,13,14,15,16] ∧
    (z=1 → t∈[1,4,6,10,13,15]) ∧
    (z=5 → t∈[5,7,9,14,16]) ∧
    Terminal5TenSixLowFifth.SourcePort r l5 := by

  unfold Port at port
  rcases port with h | h | h | h | h | h
  · rcases h with ⟨rfl,_,source,_,_,_,_,rfl,rfl⟩
    rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Terminal5TenSixLowFifth.SourcePort]
  · rcases h with ⟨rfl,_,source,_,_,_,_,rfl,rfl⟩
    rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Terminal5TenSixLowFifth.SourcePort]
  · rcases h with ⟨rfl,_,source,_,_,_,_,rfl,rfl⟩
    rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Terminal5TenSixLowFifth.SourcePort]
  · rcases h with ⟨rfl,_,source,_,_,_,_,rfl,rfl⟩
    rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Terminal5TenSixLowFifth.SourcePort]
  · rcases h with ⟨rfl,_,rfl,_,_,_,_,_,_,rfl,rfl⟩
    simp [Terminal5TenSixLowFifth.SourcePort]
  · rcases h with ⟨rfl,_,source,_,_,_,_,rfl,rfl⟩
    rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Terminal5TenSixLowFifth.SourcePort]

#print axioms image2_six
#print axioms image3_six
#print axioms image4_six
#print axioms y4_bound
#print axioms source_inverse
#print axioms x3_bounds
#print axioms source_x_inverse
#print axioms middle_one
#print axioms middle_five
#print axioms selected
#print axioms port_values
end W20ScalarT240.Terminal2ElevenNineLowSixth

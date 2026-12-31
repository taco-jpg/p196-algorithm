import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73FifteenThirteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have h := a.isLt
  omega

theorem coordinate72 (c : Fin 2) (w x k : Nat) :
    (step 72 [7,13,8+9*c.val,w,x] k).getD 3 0=
      (x+(w+c.val)/10)%10+(w+(x+k)/10)%10 := by
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

theorem fifth72_inverse (c w x k : Nat)
    (hc : c≤1) (hx : x≤18) (hk : k≤1)
    (hw : w=7 ∨ w=16)
    (image : 13=(x+(w+c)/10)%10+(w+(x+k)/10)%10) :
    x=6 ∨ x=15 := by
  have qbound : (x+k)/10≤1 := by omega
  have quotientCases : (x+k)/10=0 ∨ (x+k)/10=1 := by omega
  rcases hw with rfl | rfl
  · have oldcut : (7+c)/10=0 := by omega
    have tail : (7+(x+k)/10)%10=7+(x+k)/10 := by omega
    simp only [oldcut,Nat.add_zero,tail] at image
    rcases quotientCases with q | q <;> rw [q] at image <;> omega
  · have oldcut : (16+c)/10=1 := by omega
    have tail : (16+(x+k)/10)%10=6+(x+k)/10 := by omega
    rw [oldcut,tail] at image
    rcases quotientCases with q | q <;> rw [q] at image <;> omega

theorem coordinate71_fourth (c : Fin 2) (f e : Nat) :
    (step 71 [13,6,4+4*c.val,f] e).getD 3 0=
      f%10+(f+e)%10 := by
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

theorem coordinate71_fifth (c : Fin 2) (f t j : Nat) :
    (step 71 [13,6,4+4*c.val,f,t] j).getD 4 0=
      (t+f/10)%10+(t+j)%10 := by
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

def FourthPorts (c f e w : Nat) : Prop :=
  (w=7 ∧ f=3+10*c ∧ e=1 ∧ f/10=c) ∨
  (w=16 ∧ f=8+10*c ∧ e=0 ∧ f/10=c)

theorem fourth71_inverse (c f e w : Nat)
    (hc : c≤1) (hf : f≤18) (he : e≤1)
    (link : (f+e)/10=c)
    (image : w=f%10+(f+e)%10)
    (hw : w=7 ∨ w=16) : FourthPorts c f e w := by
  unfold FourthPorts
  rcases hw with h7 | h16
  · left
    have e1 : e=1 := by omega
    have fv : f=3+10*c := by omega
    exact ⟨h7,fv,e1,by omega⟩
  · right
    have e0 : e=0 := by omega
    have fv : f=8+10*c := by omega
    exact ⟨h16,fv,e0,by omega⟩

theorem fifth71_inverse (c t e j x : Nat)
    (hc : c≤1) (ht : t≤18) (he : e≤1) (hj : j≤1)
    (link : (t+j)/10=e)
    (image : x=(t+c)%10+(t+j)%10)
    (hx : x=6 ∨ x=15) :
    (x=6 ∧ t+c=3+10*e ∧ j=c) ∨
    (x=15 ∧ t=7+10*e ∧ j+c=1) := by
  rcases hx with h6 | h15
  · left
    exact ⟨h6,by omega,by omega⟩
  · right
    exact ⟨h15,by omega,by omega⟩

theorem coordinate70_fourth (u a c : Fin 2) (p h : Nat) :
    (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p] h).getD 3 0=
      (p+a.val)%10+(3+9*a.val+4*c.val+(p+h)/10)%10 := by
  rcases bit_cases u with hu | hu <;>
    rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    simp only [hu,ha,hc] <;> rfl

theorem coordinate70_fifth (u a c : Fin 2) (p y j : Nat) :
    (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p,y] j).getD 4 0=
      (y+(p+a.val)/10)%10+(p+(y+j)/10)%10 := by
  rcases bit_cases u with hu | hu <;>
    rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    simp only [hu,ha,hc] <;> rfl

private theorem high_source_upper (a p h : Nat)
    (ha : a≤1) (hp : p≤18) (hh : h≤1) :
    (p+a)%10+(3+9*a+4+(p+h)/10)%10≤17 := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with h0 | h1 <;> omega

private theorem three_next_upper (a p y h : Nat)
    (ha : a≤1) (hp : p≤18) (hh : h≤1)
    (image : 3=(p+a)%10+(3+9*a+(p+h)/10)%10) :
    (y+(p+a)/10)%10+(p+h)%10≤10 := by
  have qbound : (p+h)/10≤1 := by omega
  have quotientCases : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  have choices : p=0 ∨ (a=1 ∧ p=9 ∧ h=1) := by
    have ac : a=0 ∨ a=1 := by omega
    rcases ac with rfl | rfl
    · change 3=p%10+(3+(p+h)/10)%10 at image
      have tail : (3+(p+h)/10)%10=3+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
    · change 3=(p+1)%10+(12+(p+h)/10)%10 at image
      have tail : (12+(p+h)/10)%10=2+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
  rcases choices with p0 | ⟨a1,p9,h1⟩ <;> omega

private theorem eight_next_lower (a p y h : Nat)
    (ha : a≤1) (hp : p≤18) (hh : h≤1)
    (image : 8=(p+a)%10+(3+9*a+(p+h)/10)%10) :
    4≤(y+(p+a)/10)%10+(p+h)%10 := by
  have qbound : (p+h)/10≤1 := by omega
  have quotientCases : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  have choices : p=5 ∨ p=14 := by
    have ac : a=0 ∨ a=1 := by omega
    rcases ac with rfl | rfl
    · change 8=p%10+(3+(p+h)/10)%10 at image
      have tail : (3+(p+h)/10)%10=3+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
    · change 8=(p+1)%10+(12+(p+h)/10)%10 at image
      have tail : (12+(p+h)/10)%10=2+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
  rcases choices with p5 | p14 <;> omega

private theorem thirteen_next_upper (a p y h : Nat)
    (ha : a≤1) (hp : p≤18) (hh : h≤1)
    (image : 13=(p+a)%10+(3+9*a+4+(p+h)/10)%10) :
    (y+(p+a)/10)%10+(p+h)%10≤16 := by
  have qbound : (p+h)/10≤1 := by omega
  have quotientCases : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  have choices : p=6 ∨ p=15 := by
    have ac : a=0 ∨ a=1 := by omega
    rcases ac with rfl | rfl
    · change 13=p%10+(7+(p+h)/10)%10 at image
      have tail : (7+(p+h)/10)%10=7+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
    · change 13=(p+1)%10+(16+(p+h)/10)%10 at image
      have tail : (16+(p+h)/10)%10=6+(p+h)/10 := by omega
      rw [tail] at image
      rcases quotientCases with q | q <;> rw [q] at image <;> omega
  rcases choices with p6 | p15 <;> omega

def MiddlePorts (c f t e j w x : Nat) : Prop :=
  (c=0 ∧ f=8 ∧ t=7 ∧ e=0 ∧ j=1 ∧ w=16 ∧ x=15) ∨
  (c=1 ∧ f=13 ∧ t=12 ∧ e=1 ∧ j=1 ∧ w=7 ∧ x=6)

theorem middle_selected (c f t e j w x a p y h : Nat)
    (hc : c≤1) (ht : t≤18) (he : e≤1) (hj : j≤1)
    (ha : a≤1) (hp : p≤18) (hh : h≤1)
    (fourth : FourthPorts c f e w)
    (link71five : (t+j)/10=e)
    (image71five : x=(t+c)%10+(t+j)%10)
    (fifth : x=6 ∨ x=15)
    (image70four : f=(p+a)%10+(3+9*a+4*c+(p+h)/10)%10)
    (image70five : t=(y+(p+a)/10)%10+(p+h)%10) :
    MiddlePorts c f t e j w x := by
  have fifthPorts := fifth71_inverse c t e j x hc ht he hj
    link71five image71five fifth
  have choices : c=0 ∨ c=1 := by omega
  unfold FourthPorts at fourth
  unfold MiddlePorts
  rcases fourth with ⟨w7,f7,e1,fdiv⟩ | ⟨w16,f16,e0,fdiv⟩
  · rcases choices with c0 | c1
    · have f3 : f=3 := by omega
      have source : 3=(p+a)%10+(3+9*a+(p+h)/10)%10 := by
        simpa only [c0,f3,Nat.mul_zero,Nat.add_zero] using image70four
      have upper := three_next_upper a p y h ha hp hh source
      rcases fifthPorts with ⟨x6,t6,j6⟩ | ⟨x15,t15,j15⟩ <;> omega
    · rcases fifthPorts with ⟨x6,t6,j6⟩ | ⟨x15,t15,j15⟩
      · right
        exact ⟨c1,by omega,by omega,e1,by omega,w7,x6⟩
      · have f13 : f=13 := by omega
        have source : 13=(p+a)%10+(3+9*a+4+(p+h)/10)%10 := by
          simpa only [c1,f13,Nat.mul_one] using image70four
        have upper := thirteen_next_upper a p y h ha hp hh source
        omega
  · rcases choices with c0 | c1
    · rcases fifthPorts with ⟨x6,t6,j6⟩ | ⟨x15,t15,j15⟩
      · have f8 : f=8 := by omega
        have source : 8=(p+a)%10+(3+9*a+(p+h)/10)%10 := by
          simpa only [c0,f8,Nat.mul_zero,Nat.add_zero] using image70four
        have lower := eight_next_lower a p y h ha hp hh source
        omega
      · left
        exact ⟨c0,by omega,by omega,e0,by omega,w16,x15⟩
    · have upper := high_source_upper a p h ha hp hh
      have source : f=(p+a)%10+(3+9*a+4+(p+h)/10)%10 := by
        simpa only [c1,Nat.mul_one] using image70four
      omega

private theorem low_source_preimage (a p y h j b : Nat)
    (ha : a≤1) (hp : p≤18) (hy : y≤18) (hh : h≤1) (hj : j≤1)
    (cut3 : b=(p+h)/10) (cut4 : h=(y+j)/10)
    (image4 : 8=(p+a)%10+(3+9*a+(p+h)/10)%10)
    (image5 : 7=(y+(p+a)/10)%10+(p+h)%10) :
    p=5+9*b ∧ y=2+9*h := by
  have qbound : (p+h)/10≤1 := by omega
  have quotientCases : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  have pc : p=5 ∨ p=14 := by
    have ac : a=0 ∨ a=1 := by omega
    rcases ac with rfl | rfl
    · change 8=p%10+(3+(p+h)/10)%10 at image4
      have tail : (3+(p+h)/10)%10=3+(p+h)/10 := by omega
      rw [tail] at image4
      rcases quotientCases with q | q <;> rw [q] at image4 <;> omega
    · change 8=(p+1)%10+(12+(p+h)/10)%10 at image4
      have tail : (12+(p+h)/10)%10=2+(p+h)/10 := by omega
      rw [tail] at image4
      rcases quotientCases with q | q <;> rw [q] at image4 <;> omega
  have hchoices : h=0 ∨ h=1 := by omega
  rcases pc with rfl | rfl <;>
    rcases hchoices with rfl | rfl <;> constructor <;> omega

private theorem high_source_preimage (a p y h j b : Nat)
    (ha : a≤1) (hp : p≤18) (hy : y≤18) (hh : h≤1) (hj : j≤1)
    (cut3 : b=(p+h)/10) (cut4 : h=(y+j)/10)
    (image4 : 13=(p+a)%10+(3+9*a+4+(p+h)/10)%10)
    (image5 : 12=(y+(p+a)/10)%10+(p+h)%10) :
    p=6+9*b ∧ y=6+9*h := by
  have qbound : (p+h)/10≤1 := by omega
  have quotientCases : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  have pc : p=6 ∨ p=15 := by
    have ac : a=0 ∨ a=1 := by omega
    rcases ac with rfl | rfl
    · change 13=p%10+(7+(p+h)/10)%10 at image4
      have tail : (7+(p+h)/10)%10=7+(p+h)/10 := by omega
      rw [tail] at image4
      rcases quotientCases with q | q <;> rw [q] at image4 <;> omega
    · change 13=(p+1)%10+(16+(p+h)/10)%10 at image4
      have tail : (16+(p+h)/10)%10=6+(p+h)/10 := by omega
      rw [tail] at image4
      rcases quotientCases with q | q <;> rw [q] at image4 <;> omega
  have hchoices : h=0 ∨ h=1 := by omega
  rcases pc with rfl | rfl <;>
    rcases hchoices with rfl | rfl <;> constructor <;> omega

theorem source70_selected (c f t e j71 w x a p y h j70 b : Nat)
    (ha : a≤1) (hp : p≤18) (hy : y≤18) (hh : h≤1) (hj70 : j70≤1)
    (cut3 : b=(p+h)/10) (cut4 : h=(y+j70)/10)
    (middle : MiddlePorts c f t e j71 w x)
    (image4 : f=(p+a)%10+(3+9*a+4*c+(p+h)/10)%10)
    (image5 : t=(y+(p+a)/10)%10+(p+h)%10) :
    p=5+c+9*b ∧ y=2+4*c+9*h := by
  rcases middle with ⟨c0,f8,t7,e0,j1,w16,x15⟩ |
    ⟨c1,f13,t12,e1,j1,w7,x6⟩
  · have im4 : 8=(p+a)%10+(3+9*a+(p+h)/10)%10 := by
      simpa only [c0,f8,Nat.mul_zero,Nat.add_zero] using image4
    have im5 : 7=(y+(p+a)/10)%10+(p+h)%10 := t7.symm.trans image5
    have selected := low_source_preimage a p y h j70 b
      ha hp hy hh hj70 cut3 cut4 im4 im5
    simpa only [c0,Nat.mul_zero,Nat.add_zero] using selected
  · have im4 : 13=(p+a)%10+(3+9*a+4+(p+h)/10)%10 := by
      simpa only [c1,f13,Nat.mul_one] using image4
    have im5 : 12=(y+(p+a)/10)%10+(p+h)%10 := t12.symm.trans image5
    have selected := high_source_preimage a p y h j70 b
      ha hp hy hh hj70 cut3 cut4 im4 im5
    simpa only [c1,Nat.mul_one] using selected

theorem common_cuts (c f t e j w x d a4 a5 : Nat)
    (ha5 : a5≤1) (middle : MiddlePorts c f t e j w x)
    (cut3 : d=(w+a4)/10) (cut4 : a4=(x+a5)/10) :
    j=1 ∧ c+a4=1 ∧ d=a4 := by
  rcases middle with ⟨c0,f8,t7,e0,j1,w16,x15⟩ |
    ⟨c1,f13,t12,e1,j1,w7,x6⟩ <;> omega

#print axioms fifth72_inverse
#print axioms fourth71_inverse
#print axioms fifth71_inverse
#print axioms middle_selected
#print axioms source70_selected
#print axioms common_cuts
end W20ScalarT240.Terminal73FifteenThirteenIncoming

import P196.W20ScalarT240.Terminal2ElevenNineLowSixthAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightSeventh
open Terminal76Boundary Terminal2ElevenNineLowSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def r3 (t p e : Nat) : Nat := (p+t/10)%10+(t+e)%10
def v4 (x r b : Nat) : Nat := (r+(x+1)/10)%10+(r+b)%10
def u5 (k y v g : Nat) : Nat := (v+(y+k/10)/10)%10+(y+g)%10

/-- Only the three old fifth8 fibers are selected; the complete old Port
remains in the Actual caller. No old carry is replaced by a new inlet. -/
def EightPort (z t f x y k : Nat) : Prop :=
  (z=1 ∧ (t=1 ∨ t=10) ∧ f=1 ∧ x=2 ∧ y=6 ∧ k=2) ∨
  (z=1 ∧ (t=6 ∨ t=15) ∧ f=0 ∧ x=7 ∧ y=15 ∧ k=2) ∨
  (z=5 ∧ (t=7 ∨ t=16) ∧ f=1 ∧ x=12 ∧ y=6 ∧ k=11)

theorem old_eight_port (z t e a2 a3 f a4 x y r l5 : Nat)
    (old : Port z t e a2 a3 f a4 x y r l5) (eight : r=8) :
    EightPort z t f x y (2*z+a3) := by
  unfold Port at old
  unfold EightPort
  omega

theorem image2_seven (z t p e a : Nat) (hz : z=1 ∨ z=5)
    (ht : t≤18) (he : e≤1) (link : (p+a)/10=e) :
    step 2 [3,9,11,9,z,t,p] a=
      [9,13,1,1,z+10,x3 z t e,r3 t p e] := by
  have quotient : (t+e)/10=0 ∨ (t+e)/10=1 := by omega
  change [9,
    9+(3+(9+(11+(9+(z+(t+(p+a)/10)/10)/10)/10)/10)/10)%10,
    1+(9+(11+(9+(z+(t+(p+a)/10)/10)/10)/10)/10)%10,
    0+(11+(9+(z+(t+(p+a)/10)/10)/10)/10)%10,
    (z+1)%10+(9+(z+(t+(p+a)/10)/10)/10)%10,
    (t+(z+1)/10)%10+(z+(t+(p+a)/10)/10)%10,
    (p+(t+(z+1)/10)/10)%10+(t+(p+a)/10)%10]
      =[9,13,1,1,z+10,x3 z t e,r3 t p e]
  rw [link]
  rcases hz with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    simp only [hq,x3,r3] <;> rfl

theorem image3_seven (z x r a3 f b : Nat) (hz : z=1 ∨ z=5)
    (ha3 : a3≤1) (old : (x+f)/10=a3) (link : (r+b)/10=f) :
    step 3 [9,13,1,1,z+10,x,r] b=
      [0,7,3,3,2*z+a3,y4 x f,v4 x r b] := by
  have aa : a3=0 ∨ a3=1 := by omega
  change [0+(9+(13+(1+(1+(z+10+(x+(r+b)/10)/10)/10)/10)/10)/10)%10,
    4+(13+(1+(1+(z+10+(x+(r+b)/10)/10)/10)/10)/10)%10,
    2+(1+(1+(z+10+(x+(r+b)/10)/10)/10)/10)%10,
    1+(1+(z+10+(x+(r+b)/10)/10)/10)%10,
    (z+10)%10+(z+10+(x+(r+b)/10)/10)%10,
    (x+(z+10)/10)%10+(x+(r+b)/10)%10,
    (r+(x+(z+10)/10)/10)%10+(r+b)%10]
      =[0,7,3,3,2*z+a3,y4 x f,v4 x r b]
  rw [link]
  rcases hz with rfl | rfl <;>
    rcases aa with rfl | rfl <;>
    simp only [old,y4,v4] <;> rfl

theorem image4_seven (k y v g c : Nat) (hk : k=2 ∨ k=11)
    (hy : y≤18) (hg : g≤1) (link : (v+c)/10=g) :
    step 4 [0,7,3,3,k,y,v] c=
      [7,10,6,5,r5 k y g,u5 k y v g] := by
  have quotient : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  change [7+(0+(7+(3+(3+(k+(y+(v+c)/10)/10)/10)/10)/10)/10)%10,
    3+(7+(3+(3+(k+(y+(v+c)/10)/10)/10)/10)/10)%10,
    3+(3+(3+(k+(y+(v+c)/10)/10)/10)/10)%10,
    k%10+(3+(k+(y+(v+c)/10)/10)/10)%10,
    (y+k/10)%10+(k+(y+(v+c)/10)/10)%10,
    (v+(y+k/10)/10)%10+(y+(v+c)/10)%10]
      =[7,10,6,5,r5 k y g,u5 k y v g]
  rw [link]
  rcases hk with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    simp only [hq,r5,u5] <;> rfl

theorem first_bound (t p e : Nat) (ht : t=1 ∨ t=10) (he : e≤1) :
    r3 t p e≤11 := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] <;> omega

theorem second_bound (t p e : Nat) (ht : t=6 ∨ t=15) (he : e≤1) :
    5≤r3 t p e := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] <;> omega

theorem third_bound (t p e : Nat) (ht : t=7 ∨ t=16) (he : e≤1) :
    r3 t p e≤17 := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] <;> omega

theorem middle_first (r b c g : Nat) (hr : r≤11)
    (hb : b≤1) (hc : c≤1) (hg : g≤1)
    (gate : (r+b)/10=1) (link : (v4 2 r b+c)/10=g)
    (future : u5 2 6 (v4 2 r b) g=10 ∨ u5 2 6 (v4 2 r b) g=15) :
    r=9 ∧ b=1 ∧ v4 2 r b=9 ∧ g=0 ∧ c=0 ∧
      u5 2 6 (v4 2 r b) g=15 := by
  have rr : r=9 ∨ r=10 ∨ r=11 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have gg : g=0 ∨ g=1 := by omega
  rcases rr with rfl | rfl | rfl <;>
    rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases gg with rfl | rfl <;>
    simp only [v4,u5] at gate link future ⊢ <;> omega

theorem middle_second (r b c g : Nat) (hr : 5≤r)
    (hb : b≤1) (hc : c≤1) (hg : g≤1)
    (gate : (r+b)/10=0) (link : (v4 7 r b+c)/10=g)
    (future : u5 2 15 (v4 7 r b) g=10 ∨ u5 2 15 (v4 7 r b) g=15) :
    (r=6 ∧ b=1 ∧ v4 7 r b=13 ∧ g=1 ∧ u5 2 15 (v4 7 r b) g=10) ∨
    (r=9 ∧ b=0 ∧ v4 7 r b=18 ∧ g=1 ∧ u5 2 15 (v4 7 r b) g=15) := by
  have rr : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have gg : g=0 ∨ g=1 := by omega
  rcases rr with rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases gg with rfl | rfl <;>
    simp only [v4,u5] at gate link future ⊢ <;> omega

theorem middle_third (r b c g : Nat) (hr : r≤17)
    (hb : b≤1) (hc : c≤1) (hg : g≤1)
    (gate : (r+b)/10=1) (link : (v4 12 r b+c)/10=g)
    (future : u5 11 6 (v4 12 r b) g=10 ∨ u5 11 6 (v4 12 r b) g=15) :
    (r=11 ∧ b=1 ∧ v4 12 r b=4 ∧ g=0 ∧ u5 11 6 (v4 12 r b) g=10) ∨
    (r=16 ∧ b=0 ∧ v4 12 r b=13 ∧ g=1 ∧ u5 11 6 (v4 12 r b) g=10) ∨
    (r=14 ∧ b=0 ∧ v4 12 r b=9 ∧ g=0 ∧ c=0 ∧ u5 11 6 (v4 12 r b) g=15) := by
  have rr : r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 := by
    omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have gg : g=0 ∨ g=1 := by omega
  rcases rr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases gg with rfl | rfl <;>
    simp only [v4,u5] at gate link future ⊢ <;> omega

theorem incoming_first (t p e a : Nat) (ht : t=1 ∨ t=10)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=9) :
    (p=8 ∧ e=0) ∨ (p=17 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

theorem incoming_second_ten (t p e a : Nat) (ht : t=6 ∨ t=15)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=6) :
    (p=0 ∧ e=0) ∨ (t=15 ∧ p=9 ∧ e=1 ∧ a=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

theorem incoming_second_fifteen (t p e a : Nat) (ht : t=6 ∨ t=15)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=9) :
    (p=3 ∧ e=0) ∨ (p=12 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

theorem incoming_third_low (t p e a : Nat) (ht : t=7 ∨ t=16)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=11) :
    (p=4 ∧ e=0) ∨ (p=13 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

theorem incoming_third_high (t p e a : Nat) (ht : t=7 ∨ t=16)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=16) :
    (p=18 ∧ e=1) ∨ (t=7 ∧ p=9 ∧ e=0 ∧ a=0) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

theorem incoming_third_fifteen (t p e a : Nat) (ht : t=7 ∨ t=16)
    (hp : p≤18) (he : e≤1) (ha : a≤1) (gate : (p+a)/10=e)
    (value : r3 t p e=14) :
    (p=7 ∧ e=0) ∨ (p=16 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ht with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp only [r3] at value <;> omega

def SevenPort (z t p e f g a b c r v q : Nat) : Prop :=
  (z=1 ∧ (t=1 ∨ t=10) ∧ f=1 ∧ r=9 ∧ b=1 ∧ v=9 ∧ g=0 ∧ c=0 ∧ q=15 ∧
    ((p=8 ∧ e=0) ∨ (p=17 ∧ e=1))) ∨
  (z=1 ∧ (t=6 ∨ t=15) ∧ f=0 ∧ r=6 ∧ b=1 ∧ v=13 ∧ g=1 ∧ q=10 ∧
    ((p=0 ∧ e=0) ∨ (t=15 ∧ p=9 ∧ e=1 ∧ a=1))) ∨
  (z=1 ∧ (t=6 ∨ t=15) ∧ f=0 ∧ r=9 ∧ b=0 ∧ v=18 ∧ g=1 ∧ q=15 ∧
    ((p=3 ∧ e=0) ∨ (p=12 ∧ e=1))) ∨
  (z=5 ∧ (t=7 ∨ t=16) ∧ f=1 ∧ r=11 ∧ b=1 ∧ v=4 ∧ g=0 ∧ q=10 ∧
    ((p=4 ∧ e=0) ∨ (p=13 ∧ e=1))) ∨
  (z=5 ∧ (t=7 ∨ t=16) ∧ f=1 ∧ r=16 ∧ b=0 ∧ v=13 ∧ g=1 ∧ q=10 ∧
    ((p=18 ∧ e=1) ∨ (t=7 ∧ p=9 ∧ e=0 ∧ a=0))) ∨
  (z=5 ∧ (t=7 ∨ t=16) ∧ f=1 ∧ r=14 ∧ b=0 ∧ v=9 ∧ g=0 ∧ c=0 ∧ q=15 ∧
    ((p=7 ∧ e=0) ∨ (p=16 ∧ e=1)))

theorem selected (z t p e f g a b c x y k : Nat)
    (old : EightPort z t f x y k)
    (hp : p≤18) (he : e≤1) (hg : g≤1)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (link2 : (p+a)/10=e)
    (link3 : (r3 t p e+b)/10=f)
    (link4 : (v4 x (r3 t p e) b+c)/10=g)
    (future : u5 k y (v4 x (r3 t p e) b) g=10 ∨
      u5 k y (v4 x (r3 t p e) b) g=15) :
    SevenPort z t p e f g a b c (r3 t p e) (v4 x (r3 t p e) b)
      (u5 k y (v4 x (r3 t p e) b) g) := by
  rcases old with h | h | h
  · rcases h with ⟨rfl,ht,rfl,rfl,rfl,rfl⟩
    obtain ⟨hr,hb1,hv,hg0,hc0,hq⟩ :=
      middle_first _ b c g (first_bound t p e ht he) hb hc hg link3 link4 future
    have incoming := incoming_first t p e a ht hp he ha link2 hr
    exact Or.inl ⟨rfl,ht,rfl,hr,hb1,hv,hg0,hc0,hq,incoming⟩
  · rcases h with ⟨rfl,ht,rfl,rfl,rfl,rfl⟩
    rcases middle_second _ b c g (second_bound t p e ht he) hb hc hg link3 link4 future with h | h
    · rcases h with ⟨hr,hb1,hv,hg1,hq⟩
      have incoming := incoming_second_ten t p e a ht hp he ha link2 hr
      exact Or.inr (Or.inl ⟨rfl,ht,rfl,hr,hb1,hv,hg1,hq,incoming⟩)
    · rcases h with ⟨hr,hb0,hv,hg1,hq⟩
      have incoming := incoming_second_fifteen t p e a ht hp he ha link2 hr
      exact Or.inr (Or.inr (Or.inl ⟨rfl,ht,rfl,hr,hb0,hv,hg1,hq,incoming⟩))
  · rcases h with ⟨rfl,ht,rfl,rfl,rfl,rfl⟩
    rcases middle_third _ b c g (third_bound t p e ht he) hb hc hg link3 link4 future with h | h | h
    · rcases h with ⟨hr,hb1,hv,hg0,hq⟩
      have incoming := incoming_third_low t p e a ht hp he ha link2 hr
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,ht,rfl,hr,hb1,hv,hg0,hq,incoming⟩)))
    · rcases h with ⟨hr,hb0,hv,hg1,hq⟩
      have incoming := incoming_third_high t p e a ht hp he ha link2 hr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,ht,rfl,hr,hb0,hv,hg1,hq,incoming⟩))))
    · rcases h with ⟨hr,hb0,hv,hg0,hc0,hq⟩
      have incoming := incoming_third_fifteen t p e a ht hp he ha link2 hr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,ht,rfl,hr,hb0,hv,hg0,hc0,hq,incoming⟩))))

theorem port_values (z t p e f g a b c r v q : Nat)
    (port : SevenPort z t p e f g a b c r v q) :
    p∈[0,3,4,7,8,9,12,13,16,17,18] ∧
      q∈[10,15] ∧ ((t=1 ∨ t=10) → q=15) := by
  unfold SevenPort at port
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem port_at_eight (z t p e f g a b c r v q : Nat)
    (port : SevenPort z t p e f g a b c r v q) (eight : p=8) :
    r=9 := by
  unfold SevenPort at port
  omega

#print axioms old_eight_port
#print axioms image2_seven
#print axioms image3_seven
#print axioms image4_seven
#print axioms first_bound
#print axioms second_bound
#print axioms third_bound
#print axioms middle_first
#print axioms middle_second
#print axioms middle_third
#print axioms incoming_first
#print axioms incoming_second_ten
#print axioms incoming_second_fifteen
#print axioms incoming_third_low
#print axioms incoming_third_high
#print axioms incoming_third_fifteen
#print axioms selected
#print axioms port_values
#print axioms port_at_eight
end W20ScalarT240.Terminal2ElevenNineLowEightSeventh

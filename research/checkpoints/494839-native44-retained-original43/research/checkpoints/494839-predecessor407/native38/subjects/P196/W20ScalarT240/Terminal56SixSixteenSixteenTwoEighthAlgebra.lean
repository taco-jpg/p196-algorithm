import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem family_cases (j : Fin 3) : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
  have hj := j.isLt
  omega

theorem eight56_image (r a : Nat) :
    ((step 55 [7,6,3,5,8,8,2,r] a).take 8).getD 7 0=
      r%10+(r+a)%10 := by rfl

theorem seven57_image (t b : Nat) :
    ((step 56 [14,12,6,10,16,16,5,t] b).take 7).getD 6 0=
      t%10+(5+(t+b)/10)%10 := by rfl

theorem seven58_image (l c : Nat) :
    ((step 57 [8,9,7,8,14,12,l] c).take 7).getD 6 0=
      (l+1)%10+(l+c)%10 := by rfl

theorem seven59_image (m d : Nat) :
    ((step 58 [16,18,14,17,9,5,m] d).take 7).getD 6 0=
      m%10+(5+(m+d)/10)%10 := by rfl

theorem eight55_image (j : Fin 3) (r a : Nat) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [12,9,r]) a).take 8).getD 7 0=
      (r+1)%10+(9+(r+a)/10)%10 := by
  rcases family_cases j with hj | hj | hj
  · have h : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have h : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have h : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem eight54_outer_image (j : Fin 3) (z a : Nat) :
    ((step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [16,9,z]) a).take 8).getD 7 0=
      (z+1)%10+(z+a)%10 := by
  rcases family_cases j with hj | hj | hj
  · have h : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have h : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have h : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem eight54_middle_image (z a : Nat) :
    ((step 53 [12,10,5,6,7,6,4,z] a).take 8).getD 7 0=
      z%10+(z+a)%10 := by rfl

theorem next_source (r a t b l c m d n e : Nat)
    (hr : r≤18) (ha : a≤1) (ht : t≤18) (hb : b≤1)
    (hc : c≤1) (hd : d≤1)
    (sourceCut : (r+a)/10=1)
    (image56 : t=r%10+(r+a)%10)
    (image57 : l=t%10+5+(t+b)/10)
    (cut57 : (l+c)/10=0)
    (image58 : m=(l+1)%10+(l+c)%10)
    (image59 : n=m%10+5+(m+d)/10)
    (cut59 : (n+e)/10=0) :
    (r=10 ∨ r=15) ∧ (r=15 → a=0) ∧
      (l=5 ∨ (l=6 ∧ c=0)) ∧ (m+d)/10=1 := by
  have lowerL : 5≤l := by omega
  have upperL : l+c≤9 := by omega
  have upperN : n≤9 := by omega
  have smallL : l≤8 := by
    by_cases h9 : l=9
    · have c0 : c=0 := by omega
      have m9 : m=9 := by simpa only [h9,c0] using image58
      rw [m9] at image59
      omega
    · omega
  have modLow : (l+1)%10=l+1 := Nat.mod_eq_of_lt (by omega)
  have modHigh : (l+c)%10=l+c := Nat.mod_eq_of_lt (by omega)
  rw [modLow,modHigh] at image58
  have boundM : 11≤m ∧ m≤18 := by omega
  have divM : (m+d)/10=1 := by omega
  have modM : m%10=m-10 := by omega
  rw [divM,modM] at image59
  have portsL : l=5 ∨ (l=6 ∧ c=0) := by omega
  have smallT : t=0 ∨ t=1 ∨ t=10 := by
    by_cases hsmall : t≤8
    · have divT : (t+b)/10=0 := by omega
      have modT : t%10=t := Nat.mod_eq_of_lt (by omega)
      rw [divT,modT] at image57
      omega
    · by_cases h9 : t=9
      · subst t
        omega
      · have divT : (t+b)/10=1 := by omega
        have modT : t%10=t-10 := by omega
        rw [divT,modT] at image57
        omega
  have portsR : (r=10 ∨ r=15) ∧ (r=15 → a=0) := by
    rcases smallT with ht0 | ht1 | ht10 <;> omega
  exact ⟨portsR.1,portsR.2,portsL,divM⟩

theorem source54_ports (r d p : Nat) (hd : d≤1)
    (cut : (r+d)/10=0)
    (image : p=(r+1)%10+9)
    (selected : p=10 ∨ p=15) :
    (p=10 ∧ r=0) ∨ (p=15 ∧ r=5) := by
  have hr : r≤9 := by omega
  omega

theorem outer_eighth (z a r : Nat) (ha : a≤1)
    (cut : (z+a)/10=0)
    (image : r=(z+1)%10+(z+a)%10)
    (selected : r=0 ∨ r=5) :
    z=2 ∧ a=0 ∧ r=5 := by
  have hz : z≤9 := by omega
  by_cases nine : z=9
  · have zero : a=0 := by omega
    rw [nine,zero] at image
    omega
  · have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have high : (z+a)%10=z+a := Nat.mod_eq_of_lt (by omega)
    rw [low,high] at image
    omega

theorem middle_eighth (z a r : Nat) (hz : z≤18) (ha : a≤1)
    (cut : (z+a)/10=1)
    (image : r=z%10+(z+a)%10)
    (selected : r=0 ∨ r=5) :
    (z=10 ∧ a=0 ∧ r=0) ∨ (z=12 ∧ a=1 ∧ r=5) := by
  omega

theorem incoming_r (r d : Nat) (hr : r≤18) (hd : d≤1)
    (image : r%10+(6+(r+d)/10)%10=9) : r=3 ∨ r=12 := by
  have q : (r+d)/10≤1 := by omega
  have rem : (6+(r+d)/10)%10=6+(r+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem] at image
  by_cases small : r≤8
  · have quotient : (r+d)/10=0 := by omega
    have digit : r%10=r := Nat.mod_eq_of_lt (by omega)
    rw [quotient,digit] at image
    exact Or.inl (by omega)
  · by_cases nine : r=9
    · rw [nine] at image
      omega
    · have quotient : (r+d)/10=1 := by omega
      have digit : r%10=r-10 := by omega
      rw [quotient,digit] at image
      exact Or.inr (by omega)

theorem incoming_eighth (r l n d e : Nat)
    (hr : r=3 ∨ r=12) (hl : l≤1) (hn : n≤18) (hd : d≤1) (he : e≤1)
    (link : d=(n+e)/10)
    (image : (n+(r+l)/10)%10+(r+d)%10=2) :
    r=12 ∧ d=0 ∧ n=9 ∧ e=0 := by
  rcases hr with rfl | rfl
  · have low : (3+l)/10=0 := by omega
    have high : (3+d)%10=3+d := Nat.mod_eq_of_lt (by omega)
    rw [low,high] at image
    omega
  · have low : (12+l)/10=1 := by omega
    have high : (12+d)%10=2+d := by omega
    rw [low,high] at image
    have dzero : d=0 := by omega
    have nbound : n≤9 := by omega
    have nvalue : n=9 := by
      by_cases nine : n=9
      · exact nine
      · have digit : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
        rw [digit] at image
        omega
    exact ⟨rfl,dzero,nvalue,by omega⟩

theorem source53_injective (j k : Fin 3)
    (same : Terminal56SixSixteenSixthSource.source53 j=
      Terminal56SixSixteenSixthSource.source53 k) : j.val=k.val := by
  rcases family_cases j with hj | hj | hj <;>
    rcases family_cases k with hk | hk | hk <;>
    simp [Terminal56SixSixteenSixthSource.source53,hj,hk] at same ⊢

theorem source_two_coordinates (j x y u t p a b A C : Nat)
    (sixth54 : u=x%10+(x+a)%10)
    (link53 : a=(y+A)/10) (hp : p=2)
    (selected :
      ((j=0 ∨ j=2) ∧
        ((x=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven y A b t p C) ∨
         (x=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen y A b t p C))) ∨
      (j=1 ∧ x=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle y A b t p C)) :
    (((j=0 ∨ j=2) ∧ x=16 ∧ y=9 ∧ A=0) ∨
      (j=1 ∧ x=6 ∧ y=4 ∧ A=1)) ∧ u=12 ∧ t=9 ∧ b=0 := by
  rcases selected with ⟨hj,choice⟩ | ⟨hj,hx,picked⟩
  · rcases choice with ⟨hx,picked⟩ | ⟨hx,picked⟩
    · unfold Terminal56SixSixteenSixteenSeventh.OuterEleven at picked
      omega
    · have vals : y=9 ∧ A=0 ∧ t=9 ∧ b=0 := by
        unfold Terminal56SixSixteenSixteenSeventh.OuterSixteen at picked
        omega
      obtain ⟨hy,hA,ht,hb⟩ := vals
      have ha : a=0 := by simpa only [hy,hA] using link53
      have hu : u=12 := by simpa only [hx,ha] using sixth54
      exact ⟨Or.inl ⟨hj,hx,hy,hA⟩,hu,ht,hb⟩
  · have vals : y=4 ∧ A=1 ∧ t=9 ∧ b=0 := by
      unfold Terminal56SixSixteenSixteenSeventh.Middle at picked
      omega
    obtain ⟨hy,hA,ht,hb⟩ := vals
    have ha : a=0 := by simpa only [hy,hA] using link53
    have hu : u=12 := by simpa only [hx,ha] using sixth54
    exact ⟨Or.inr ⟨hj,hx,hy,hA⟩,hu,ht,hb⟩

theorem physical_eight (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (sourceCut : (scalar (base+55)+scalarCarry (base+55))/10=1)
    (image : scalar (base+56)=
      (scalar (base+55))%10+(scalar (base+55)+scalarCarry (base+55))%10) :
    False := by
  rcases hb with rfl | rfl | rfl
  · have impossible : ¬(scalar 56=(scalar 55)%10+
        (scalar 55+scalarCarry 55)%10) := by decide +kernel
    exact impossible image
  · have impossible : ¬(scalar 136=(scalar 135)%10+
        (scalar 135+scalarCarry 135)%10) := by decide +kernel
    exact impossible image
  · have impossible : ¬((scalar 215+scalarCarry 215)/10=1) := by decide +kernel
    exact impossible sourceCut

#print axioms eight56_image
#print axioms seven57_image
#print axioms seven58_image
#print axioms seven59_image
#print axioms eight55_image
#print axioms eight54_outer_image
#print axioms eight54_middle_image
#print axioms next_source
#print axioms source54_ports
#print axioms outer_eighth
#print axioms middle_eighth
#print axioms incoming_r
#print axioms incoming_eighth
#print axioms source53_injective
#print axioms source_two_coordinates
#print axioms physical_eight
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEighth

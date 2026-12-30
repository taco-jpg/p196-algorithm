import P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem future_ports (k e : Nat) (hk : k≤16) (he : e≤1)
    (cut : (k+e)/10=1)
    (nextBound : (k+1)%10+(k+e)%10≤9) :
    9≤k ∧ k≤14 ∧ (k=9 → e=1) ∧ (k=14 → e=0) := by
  have low : 9≤k := by omega
  have rem := Nat.mod_add_div (k+e) 10
  rw [cut] at rem
  by_cases h9 : k=9
  · subst k
    omega
  · have ten : 10≤k := by omega
    have div : (k+1)/10=1 := by omega
    have nextRem := Nat.mod_add_div (k+1) 10
    rw [div] at nextRem
    omega

theorem incoming_band (s d k : Nat) (hs : s≤18) (hd : d≤1)
    (image : k=(s+1)%10+(16+(s+d)/10)%10)
    (range : 9≤k ∧ k≤14) :
    (2≤s ∧ s≤7) ∨ (11≤s ∧ s≤16) := by
  have qbound : (s+d)/10≤1 := by omega
  have high : (16+(s+d)/10)%10=6+(s+d)/10 := by omega
  rw [high] at image
  by_cases small : s≤8
  · have zero : (s+d)/10=0 := by omega
    have remainder : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    rw [zero,remainder] at image
    exact Or.inl (by omega)
  · by_cases nine : s=9
    · subst s
      omega
    · have large : 10≤s := by omega
      have div : (s+d)/10=1 := by omega
      have divNext : (s+1)/10=1 := by omega
      have rem := Nat.mod_add_div (s+1) 10
      rw [divNext] at rem
      rw [div] at image
      exact Or.inr (by omega)

def Seventh55Ports (p c : Nat) : Prop :=
  p∈[1,2,3,5,6,7,8] ∧ (p=5 → c=1) ∧ (p=8 → c=0)

theorem seventh55_ports (p c s : Nat) (hc : c≤1)
    (image : s=2*p+c)
    (band : (2≤s ∧ s≤7) ∨ (11≤s ∧ s≤16)) :
    Seventh55Ports p c := by
  unfold Seventh55Ports
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem sixth58_image (k e : Nat) :
    ((step 57 [8,9,7,8,14,k] e).take 6).getD 5 0=
      (k+1)%10+(k+e)%10 := by rfl

private theorem family_cases (j : Fin 3) : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
  have bound := j.isLt
  omega

theorem sixth54_image (j : Fin 3) (x : Fin 19) (a : Fin 2) :
    (Terminal56SixSixteenSixthSource.row54 j x a).getD 5 0=
      x.val%10+(x.val+a.val)%10 := by
  rcases family_cases j with hj | hj | hj
  · have eqj : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

def next54 (j : Fin 3) (x y a : Nat) : List Nat :=
  (step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [x,y]) a).take 7

def next55 (j : Fin 3) (u t b : Nat) : List Nat :=
  (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u,t]) b).take 7

def low54five (j : Fin 3) : Nat := if j.val=0 then 0 else 1

theorem seventh54_image (j : Fin 3) (x y a : Nat) :
    (next54 j x y a).getD 6 0=
      (y+x/10)%10+(y+a)%10 := by
  rcases family_cases j with hj | hj | hj
  · have eqj : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem seventh55_image (j : Fin 3) (u t b : Nat) :
    (next55 j u t b).getD 6 0=
      (t+(u+low54five j)/10)%10+(u+(t+b)/10)%10 := by
  rcases family_cases j with hj | hj | hj
  · have eqj : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have eqj : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem low54six (j : Fin 3) (u : Nat) (hu : u=3 ∨ u=12) :
    (u+low54five j)/10=u/10 := by
  have bound : low54five j≤1 := by
    unfold low54five
    split <;> omega
  rcases hu with rfl | rfl <;> omega

theorem middle_preimage (w z f L : Nat)
    (hw : w=4 ∨ w=13) (hz : z≤18) (hf : f≤1) (hL : L≤1)
    (image : (z+(w+L)/10)%10+(w+(z+f)/10)%10=6) :
    z=2 ∨ z=11 := by
  have bound : (z+f)/10≤1 := by omega
  have casesQ := bit_cases ((z+f)/10) bound
  rcases hw with rfl | rfl
  · have low : (4+L)/10=0 := by omega
    have high : (4+(z+f)/10)%10=4+(z+f)/10 := by omega
    rw [low,high,Nat.add_zero] at image
    rcases casesQ with zero | one
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have low : (13+L)/10=1 := by omega
    have high : (13+(z+f)/10)%10=3+(z+f)/10 := by omega
    rw [low,high] at image
    rcases casesQ with zero | one
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem middle_high_digit (z f : Nat) (hz : z=2 ∨ z=11) (hf : f≤1) :
    1≤(z+f)%10 := by
  rcases hz with rfl | rfl <;> omega

def OuterEleven (y a B t p c : Nat) : Prop :=
  (y=9 ∧ a=1 ∧ t=0 ∧ B=0 ∧ p=3) ∨
  (y=10 ∧ a=1 ∧ t=2 ∧ B=0 ∧ p=5 ∧ c=1) ∨
  (y=11 ∧ a=0 ∧ t=3 ∧ B=0 ∧ p=6)

theorem outer_eleven (y a B b t p c : Nat)
    (ha : a≤1) (hB : B≤1) (hb : b≤1)
    (range : 9≤y ∧ y≤11) (corner : y=11 → a=0)
    (sourceCut : (y+a)/10=1)
    (image54 : t=(y+1)%10+(y+a)%10)
    (link54 : B=(t+b)/10)
    (image55 : p=t%10+(3+B)%10)
    (ports : Seventh55Ports p c) :
    OuterEleven y a B t p c := by
  obtain ⟨values,c5,c8⟩ := ports
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  have div : (y+1)/10=1 := by omega
  have rem1 := Nat.mod_add_div (y+1) 10
  have rem2 := Nat.mod_add_div (y+a) 10
  rw [div] at rem1
  rw [sourceCut] at rem2
  have small : t≤3 := by omega
  have zero : B=0 := by omega
  have rt : t%10=t := Nat.mod_eq_of_lt (by omega)
  have high : (3+B)%10=3 := by rw [zero]
  rw [rt,high] at image55
  unfold OuterEleven
  omega

def OuterSixteen (y a B t p c : Nat) : Prop :=
  (y=6 ∧ B=1 ∧
    ((a=0 ∧ t=13 ∧ p=7) ∨ (a=1 ∧ t=14 ∧ p=8 ∧ c=0))) ∨
  (y=9 ∧ a=0 ∧ t=9 ∧ p=2+B)

theorem outer_sixteen (y a B b t p c : Nat)
    (ha : a≤1) (hB : B≤1) (hb : b≤1)
    (range : 6≤y ∧ y≤9) (sourceCut : (y+a)/10=0)
    (image54 : t=(y+1)%10+(y+a)%10)
    (link54 : B=(t+b)/10)
    (image55 : p=(t+1)%10+(12+B)%10)
    (ports : Seventh55Ports p c) :
    OuterSixteen y a B t p c := by
  obtain ⟨values,c5,c8⟩ := ports
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  have ra : (y+a)%10=y+a := Nat.mod_eq_of_lt (by omega)
  have high : (12+B)%10=2+B := by omega
  rw [ra] at image54
  rw [high] at image55
  by_cases nine : y=9
  · have zero : a=0 := by omega
    have tv : t=9 := by simpa only [nine,zero] using image54
    have pv : p=2+B := by
      simpa only [tv,(show (9+1)%10=0 from rfl),Nat.zero_add] using image55
    exact Or.inr ⟨nine,zero,tv,pv⟩
  · have ry : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    rw [ry] at image54
    have trange : 13≤t ∧ t≤18 := by omega
    have one : B=1 := by omega
    have div : (t+1)/10=1 := by omega
    have rem := Nat.mod_add_div (t+1) 10
    rw [div] at rem
    unfold OuterSixteen
    omega

def Middle (y a B t p c : Nat) : Prop :=
  (y=1 ∧ B=0 ∧
    ((a=0 ∧ t=2 ∧ p=5 ∧ c=1) ∨ (a=1 ∧ t=3 ∧ p=6))) ∨
  (y=2 ∧ B=0 ∧
    ((a=0 ∧ t=4 ∧ p=7) ∨ (a=1 ∧ t=5 ∧ p=8 ∧ c=0))) ∨
  (y=4 ∧ a=1 ∧ t=9 ∧ p=2+B) ∨
  (y=5 ∧ a=1 ∧ t=11 ∧ B=1 ∧ p=5 ∧ c=1) ∨
  (y=6 ∧ B=1 ∧ t=12+a ∧ p=6+a) ∨
  (y=7 ∧ a=0 ∧ t=14 ∧ B=1 ∧ p=8 ∧ c=0)

private theorem seventh55_upper (p c : Nat) (ports : Seventh55Ports p c) :
    p≤8 := by
  have values := ports.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

private theorem seventh55_not_four (p c : Nat) (ports : Seventh55Ports p c) :
    p≠4 := by
  intro four
  have values : (4 : Nat)∈[1,2,3,5,6,7,8] := by
    simpa only [four] using ports.1
  exact (by decide : ¬((4 : Nat)∈[1,2,3,5,6,7,8])) values

theorem middle_selection (y a B b t p c : Nat)
    (ha : a≤1) (hB : B≤1) (hb : b≤1) (lower : 1≤y)
    (sourceCut : (y+a)/10=0)
    (image54 : t=y%10+(y+a)%10)
    (link54 : B=(t+b)/10)
    (image55 : p=(t+1)%10+(12+B)%10)
    (ports : Seventh55Ports p c) :
    Middle y a B t p c := by
  have upper : p≤8 := seventh55_upper p c ports
  have notFour : p≠4 := seventh55_not_four p c ports
  have c5 : p=5 → c=1 := ports.2.1
  have c8 : p=8 → c=0 := ports.2.2
  clear ports
  have ymax : y≤9 := by omega
  have ry : y%10=y := Nat.mod_eq_of_lt (by omega)
  have ra : (y+a)%10=y+a := Nat.mod_eq_of_lt (by omega)
  have high : (12+B)%10=2+B := by omega
  rw [ry,ra] at image54
  rw [high] at image55
  have tmax : t≤18 := by omega
  by_cases small : t≤8
  · have Bzero : B=0 := by omega
    have low : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [low,Bzero] at image55
    have ycases : y=1 ∨ y=2 := by omega
    rcases ycases with yone | ytwo
    · rcases bit_cases a ha with azero | aone
      · have ttwo : t=2 := by omega
        have pfive : p=5 := by omega
        exact Or.inl ⟨yone,Bzero,Or.inl ⟨azero,ttwo,pfive,c5 pfive⟩⟩
      · have tthree : t=3 := by omega
        have psix : p=6 := by omega
        exact Or.inl ⟨yone,Bzero,Or.inr ⟨aone,tthree,psix⟩⟩
    · rcases bit_cases a ha with azero | aone
      · have tfour : t=4 := by omega
        have pseven : p=7 := by omega
        exact Or.inr (Or.inl ⟨ytwo,Bzero,Or.inl ⟨azero,tfour,pseven⟩⟩)
      · have tfive : t=5 := by omega
        have peight : p=8 := by omega
        exact Or.inr (Or.inl ⟨ytwo,Bzero,Or.inr ⟨aone,tfive,peight,c8 peight⟩⟩)
  · by_cases nine : t=9
    · have yfour : y=4 := by omega
      have aone : a=1 := by omega
      have pv : p=2+B := by
        simpa only [nine,(show (9+1)%10=0 from rfl),Nat.zero_add] using image55
      exact Or.inr (Or.inr (Or.inl ⟨yfour,aone,nine,pv⟩))
    · have Bone : B=1 := by omega
      have qone : (t+1)/10=1 := by omega
      have rem := Nat.mod_add_div (t+1) 10
      rw [qone] at rem
      have pt : p+6=t := by omega
      have ycases : y=5 ∨ y=6 ∨ y=7 := by omega
      rcases ycases with yfive | ysix | yseven
      · have aone : a=1 := by omega
        have televen : t=11 := by omega
        have pfive : p=5 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨yfive,aone,televen,Bone,pfive,c5 pfive⟩)))
      · have tvalue : t=12+a := by omega
        have pvalue : p=6+a := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ysix,Bone,tvalue,pvalue⟩))))
      · have azero : a=0 := by omega
        have tfourteen : t=14 := by omega
        have peight : p=8 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨yseven,azero,tfourteen,Bone,peight,c8 peight⟩)))))

theorem selected_values (y a B t p c : Nat) (ha : a≤1) (hB : B≤1)
    (selected : OuterEleven y a B t p c ∨
      OuterSixteen y a B t p c ∨ Middle y a B t p c) :
    p∈[2,3,5,6,7,8] := by
  unfold OuterEleven OuterSixteen Middle at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega


theorem outer_eleven_values (y a B t p c : Nat)
    (selected : OuterEleven y a B t p c) :
    y∈[9,10,11] ∧ B=0 := by
  unfold OuterEleven at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem outer_sixteen_values (y a B t p c : Nat)
    (selected : OuterSixteen y a B t p c) : y=6 ∨ y=9 := by
  unfold OuterSixteen at selected
  omega

theorem middle_values (y a B t p c : Nat)
    (selected : Middle y a B t p c) : y∈[1,2,4,5,6,7] := by
  unfold Middle at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms future_ports
#print axioms incoming_band
#print axioms seventh55_ports
#print axioms sixth58_image
#print axioms sixth54_image
#print axioms seventh54_image
#print axioms seventh55_image
#print axioms middle_preimage
#print axioms outer_eleven
#print axioms outer_sixteen
#print axioms middle_selection
#print axioms selected_values
end W20ScalarT240.Terminal56SixSixteenSixteenSeventh

import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53IncomingBounds
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The seven retained phase52 triples, projected to their last two cells. -/
def Source52 (s t : Nat) : Prop :=
  (s=8 ∧ (t=6 ∨ t=11 ∨ t=15)) ∨
    (s=17 ∧ (t=2 ∨ t=6 ∨ t=11 ∨ t=15))

def low3 (s t : Nat) : Nat := (t+(s+1)/10)/10
def cut3 (u v d : Nat) : Nat := (u+(v+d)/10)/10
def second53 (s t B : Nat) : Nat :=
  (t+(s+1)/10)%10+(s+(t+B)/10)%10
def third53 (s t u B : Nat) : Nat :=
  (u+low3 s t)%10+(t+B)%10
def fourth53 (s t u v C : Nat) : Nat :=
  (v+(u+low3 s t)/10)%10+(u+C)%10
def row53 (s t u v d : Nat) : List Nat :=
  (step 52 [13,s,t,u,v] d).take 4

/-- One literal moving52 edge. Its depth4 inlet is the quotient of
the displayed fifth cell plus the independent depth5 inlet. -/
theorem coordinate_image (s t u v d : Nat) :
    (row53 s t u v d).getD 1 0=second53 s t (cut3 u v d) ∧
    (row53 s t u v d).getD 2 0=third53 s t u (cut3 u v d) ∧
    (row53 s t u v d).getD 3 0=fourth53 s t u v ((v+d)/10) := by
  exact ⟨rfl,rfl,rfl⟩

private theorem carry_bounds (u v d : Nat) (hu : u≤18) (hv : v≤18)
    (hd : d≤1) : (v+d)/10≤1 ∧ cut3 u v d≤1 := by
  have hC : (v+d)/10≤1 := by omega
  refine ⟨hC,?_⟩
  unfold cut3
  omega

/-- The cross-family triples remain present: both second52 families
can feed each admitted second53 value. -/
theorem second_ten (s t B : Nat) (hsrc : Source52 s t) (hB : B≤1)
    (h : second53 s t B=10) :
    (t=2 ∧ low3 s t=0) ∨ (t=11 ∧ low3 s t=1) := by
  rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rcases ht with rfl | rfl | rfl
    · have hq : (6+B)/10=0 := by omega
      have bad : 14=10 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 14=10) bad)
    · exact Or.inr ⟨rfl,rfl⟩
    · have hq : (15+B)/10=1 := by omega
      have bad : 14=10 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 14=10) bad)
  · rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · have hq : (6+B)/10=0 := by omega
      have bad : 14=10 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 14=10) bad)
    · exact Or.inr ⟨rfl,rfl⟩
    · have hq : (15+B)/10=1 := by omega
      have bad : 14=10 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 14=10) bad)

theorem second_fourteen (s t B : Nat) (hsrc : Source52 s t) (hB : B≤1)
    (h : second53 s t B=14) :
    (t=6 ∧ low3 s t=0) ∨ (t=15 ∧ low3 s t=1) := by
  rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rcases ht with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · have hq : (11+B)/10=1 := by omega
      have bad : 10=14 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 10=14) bad)
    · exact Or.inr ⟨rfl,rfl⟩
  · rcases ht with rfl | rfl | rfl | rfl
    · have hq : (2+B)/10=0 := by omega
      have bad : 10=14 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 10=14) bad)
    · exact Or.inl ⟨rfl,rfl⟩
    · have hq : (11+B)/10=1 := by omega
      have bad : 10=14 := by simpa only [second53,hq] using h
      exact False.elim ((by decide : ¬ 10=14) bad)
    · exact Or.inr ⟨rfl,rfl⟩

private theorem five_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+2+(u+C)/10=5 ∨ (u+1)%10+1+(u+C)/10=5) :
    u=3 ∨ u=12 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

private theorem ten_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+6+(u+C)/10=10 ∨ (u+1)%10+5+(u+C)/10=10) :
    u=4 ∨ u=13 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

private theorem fifteen_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+6+(u+C)/10=15 ∨ (u+1)%10+5+(u+C)/10=15) :
    (u=9 ∧ C=0) ∨ u=18 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem five_source_of_image (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,10,5]) :
    u=3 ∨ u=12 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have h2 := take_value _ [12,10,5] 3 1 (by decide) hp
  have h3 := take_value _ [12,10,5] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have selected : u=3 ∨ u=12 := by
    apply five_source u ((v+d)/10) hu hC
    rcases second_ten s t (cut3 u v d) hsrc hB h2 with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (2+cut3 u v d)%10=2+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (11+cut3 u v d)%10=1+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  exact selected

theorem five_fourth_lower (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,10,5]) :
    2≤(row53 s t u v d).getD 3 0 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have selected := five_source_of_image s t u v d hsrc hu hv hd hp
  have lower : 2≤(u+(v+d)/10)%10 := by
    rcases selected with rfl | rfl <;> omega
  rw [(coordinate_image s t u v d).2.2]
  unfold fourth53
  omega

private theorem ten_source_of_image (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,10]) :
    u=4 ∨ u=13 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have h2 := take_value _ [12,14,10] 3 1 (by decide) hp
  have h3 := take_value _ [12,14,10] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have selected : u=4 ∨ u=13 := by
    apply ten_source u ((v+d)/10) hu hC
    rcases second_fourteen s t (cut3 u v d) hsrc hB h2 with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (6+cut3 u v d)%10=6+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (15+cut3 u v d)%10=5+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  exact selected

theorem ten_fourth_upper (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,10]) :
    (row53 s t u v d).getD 3 0≤14 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have selected := ten_source_of_image s t u v d hsrc hu hv hd hp
  have upper : (u+(v+d)/10)%10≤5 := by
    rcases selected with rfl | rfl <;> omega
  have lowBound := Nat.mod_lt (v+(u+low3 s t)/10) (by decide : 0<10)
  rw [(coordinate_image s t u v d).2.2]
  unfold fourth53
  omega

theorem fifteen_fourth_lower (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,15]) :
    8≤(row53 s t u v d).getD 3 0 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have h2 := take_value _ [12,14,15] 3 1 (by decide) hp
  have h3 := take_value _ [12,14,15] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have selected : (u=9 ∧ (v+d)/10=0) ∨ u=18 := by
    apply fifteen_source u ((v+d)/10) hu hC
    rcases second_fourteen s t (cut3 u v d) hsrc hB h2 with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (6+cut3 u v d)%10=6+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (15+cut3 u v d)%10=5+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  have lower : 8≤(u+(v+d)/10)%10 := by
    rcases selected with ⟨rfl,hzero⟩ | rfl <;> omega
  rw [(coordinate_image s t u v d).2.2]
  unfold fourth53
  omega


private theorem low3_bound (s t : Nat) (hsrc : Source52 s t) : low3 s t≤1 := by
  rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rcases ht with rfl | rfl | rfl <;> decide
  · rcases ht with rfl | rfl | rfl | rfl <;> decide

def cut5wide (w z f : Nat) : Nat := (w+(z+f)/10)/10
def row53wide (s t u v w z f : Nat) : List Nat :=
  (step 52 [13,s,t,u,v,w,z] f).take 6

theorem wide_four (s t u v w z f : Nat) :
    (row53wide s t u v w z f).take 4=
      row53 s t u v (cut5wide w z f) := by
  rfl

theorem wide_fifth (s t u v w z f : Nat) :
    (row53wide s t u v w z f).getD 4 0=
      (w+(v+(u+low3 s t)/10)/10)%10+(v+cut5wide w z f)%10 := by
  rfl

theorem wide_sixth (s t u v w z f : Nat) :
    (row53wide s t u v w z f).getD 5 0=
      (z+(w+(v+(u+low3 s t)/10)/10)/10)%10+(w+(z+f)/10)%10 := by
  rfl

private theorem five_fourth_source (u v d L : Nat)
    (hu : u=3 ∨ u=12) (hv : v≤18) (hd : d≤1) (hL : L≤1)
    (h : (v+(u+L)/10)%10+(u+(v+d)/10)%10=6) :
    v=3 ∨ v=12 := by
  have hq : (v+d)/10≤1 := by omega
  apply five_source v d hv hd
  rcases hu with rfl | rfl
  · have hlow : (3+L)/10=0 := by omega
    have hhigh : (3+(v+d)/10)%10=3+(v+d)/10 := by omega
    rw [hlow,Nat.add_zero,hhigh] at h
    exact Or.inl (by omega)
  · have hlow : (12+L)/10=1 := by omega
    have hhigh : (12+(v+d)/10)%10=2+(v+d)/10 := by omega
    rw [hlow,hhigh] at h
    exact Or.inr (by omega)

private theorem ten_fourth_source (u v d L : Nat)
    (hu : u=4 ∨ u=13) (hv : v≤18) (hd : d≤1) (hL : L≤1)
    (h : (v+(u+L)/10)%10+(u+(v+d)/10)%10=11) :
    v=7 ∨ v=16 := by
  have hq : (v+d)/10≤1 := by omega
  have hqCases : (v+d)/10=0 ∨ (v+d)/10=1 := by omega
  rcases hu with rfl | rfl
  · have hlow : (4+L)/10=0 := by omega
    have hhigh : (4+(v+d)/10)%10=4+(v+d)/10 := by omega
    rw [hlow,Nat.add_zero,hhigh] at h
    have hvq : v/10=0 ∨ v/10=1 := by omega
    rcases hvq with hvq | hvq <;> rcases hqCases with hqCases | hqCases <;> omega
  · have hlow : (13+L)/10=1 := by omega
    have hhigh : (13+(v+d)/10)%10=3+(v+d)/10 := by omega
    rw [hlow,hhigh] at h
    have hvq : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
    rcases hvq with hvq | hvq <;> rcases hqCases with hqCases | hqCases <;> omega

private theorem five_tail_excluded (u v w z E D L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) (hw : w≤18)
    (hE : E≤1) (hD : D=(w+E)/10) (hL : L≤1)
    (h5 : (w+(v+(u+L)/10)/10)%10+(v+D)%10=2)
    (h6 : (z+(w+(v+(u+L)/10)/10)/10)%10+(w+E)%10=4) : False := by
  have hDb : D≤1 := by omega
  have hLow : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  rw [hLow] at h5 h6
  rcases hv with rfl | rfl
  · have high : 3≤(3+D)%10 := by omega
    omega
  · have hzero : D=0 := by omega
    have hw9 : w=9 := by omega
    have hEzero : E=0 := by omega
    have lower : 9≤(z+(w+12/10)/10)%10+(w+E)%10 := by
      rw [hw9,hEzero]
      omega
    rw [h6] at lower
    exact (by decide : ¬ 9≤4) lower

/-- New incoming52 obstruction to one complete low58 source row.
The fifth and sixth outputs share the same depth6 suffix carry. -/
theorem five_six_two_four_excluded (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : row53wide s t u v w z f=[12,10,5,6,2,4]) : False := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by
    unfold cut5wide
    omega
  have small : row53 s t u v (cut5wide w z f)=[12,10,5,6] := by
    simpa only [wide_four] using congrArg (List.take 4) hp
  have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,10,5] := by
    simpa only [] using congrArg (List.take 3) small
  have selectedU := five_source_of_image s t u v (cut5wide w z f)
    hsrc hu hv hD h3
  have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
  change (row53 s t u v (cut5wide w z f)).getD 3 0=6 at h4
  rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
  have selectedV := five_fourth_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4
  have h5 := congrArg (fun q : List Nat => q.getD 4 0) hp
  have h6 := congrArg (fun q : List Nat => q.getD 5 0) hp
  change (row53wide s t u v w z f).getD 4 0=2 at h5
  change (row53wide s t u v w z f).getD 5 0=4 at h6
  rw [wide_fifth] at h5
  rw [wide_sixth] at h6
  exact five_tail_excluded u v w z ((z+f)/10) (cut5wide w z f)
    (low3 s t) selectedU selectedV hw hE rfl (low3_bound s t hsrc) h5 h6

/-- The other retained low58 family already fails at its fifth output. -/
theorem ten_eleven_one_excluded (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,14,10,11,1]) : False := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by
    unfold cut5wide
    omega
  have small : row53 s t u v (cut5wide w z f)=[12,14,10,11] := by
    simpa only [List.take_take,wide_four] using congrArg (List.take 4) hp
  have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,14,10] := by
    simpa only [] using congrArg (List.take 3) small
  have selectedU := ten_source_of_image s t u v (cut5wide w z f)
    hsrc hu hv hD h3
  have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
  change (row53 s t u v (cut5wide w z f)).getD 3 0=11 at h4
  rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
  have selectedV := ten_fourth_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4
  have h5 := take_value _ [12,14,10,11,1] 5 4 (by decide) hp
  change (row53wide s t u v w z f).getD 4 0=1 at h5
  rw [wide_fifth] at h5
  have high : 6≤(v+cut5wide w z f)%10 := by
    rcases selectedV with rfl | rfl <;> omega
  omega

#print axioms coordinate_image
#print axioms second_ten
#print axioms second_fourteen
#print axioms five_fourth_lower
#print axioms ten_fourth_upper
#print axioms fifteen_fourth_lower
#print axioms wide_four
#print axioms wide_fifth
#print axioms wide_sixth
#print axioms five_six_two_four_excluded
#print axioms ten_eleven_one_excluded
end W20ScalarT240.Terminal53IncomingBounds

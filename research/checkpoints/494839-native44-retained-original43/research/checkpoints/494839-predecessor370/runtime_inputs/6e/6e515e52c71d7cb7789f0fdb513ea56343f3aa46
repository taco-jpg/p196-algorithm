import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
import P196.W20ScalarT240.Terminal53Low58IncomingAlgebra

namespace W20ScalarT240.Terminal56SixFifteenThreeClosed
open Terminal76Boundary Terminal53IncomingBounds Terminal53Low58Incoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The same odd55 sixth cell and its actual cut5-one inlet. -/
theorem sixth_three_source (v f : Nat) (hv : v≤14) (hf : f≤1)
    (cut : (v+f)/10=1) (image : v%10+(v+f)%10=3) :
    v=11 ∧ f=1 := by
  omega

/-- The same shifted54 sixth cell; the fifth low and high carries are
derived from the retained adjacent coefficients. -/
theorem eleven_source (u v L d : Nat)
    (hu : u=4 ∨ u=13) (hv : v≤18) (hL : L≤1) (hd : d≤1)
    (image : (v+(u+L)/10)%10+(u+(v+d)/10)%10=11) :
    v=7 ∨ v=16 := by
  have hC : (v+d)/10≤1 := by omega
  have qcases : (v+d)/10=0 ∨ (v+d)/10=1 := by omega
  have vq : v/10≤1 := by omega
  have vq1 : (v+1)/10≤1 := by omega
  have vr : v%10+10*(v/10)=v := Nat.mod_add_div v 10
  have vr1 : (v+1)%10+10*((v+1)/10)=v+1 := Nat.mod_add_div (v+1) 10
  rcases hu with rfl | rfl
  · have low : (4+L)/10=0 := by omega
    have high : (4+(v+d)/10)%10=4+(v+d)/10 := by omega
    rw [low,Nat.add_zero,high] at image
    rcases qcases with qzero | qone
    · have upper : v+d≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤v+d := by omega
      rw [qone] at image
      exact Or.inr (by omega)
  · have low : (13+L)/10=1 := by omega
    have high : (13+(v+d)/10)%10=3+(v+d)/10 := by omega
    rw [low,high] at image
    rcases qcases with qzero | qone
    · have upper : v+d≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤v+d := by omega
      rw [qone] at image
      exact Or.inr (by omega)

def row54 (i : Fin 3) (k p x c : Nat) : List Nat :=
  (step 53 (source53 i ++ [k,p,x]) c).take 6

private theorem index_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem row54_fields (i : Fin 3) (k p x c : Nat) :
    (row54 i k p x c).getD 3 0=
      (k+lowThree i)%10+(k+(p+(x+c)/10)/10)%10 ∧
    (row54 i k p x c).getD 4 0=
      (p+(k+lowThree i)/10)%10+(p+(x+c)/10)%10 ∧
    (row54 i k p x c).getD 5 0=
      (x+(p+(k+lowThree i)/10)/10)%10+(x+c)%10 := by
  rcases index_cases i with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

private theorem middle_zero (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0)
    (image : p%10+(p+b)%10=4 ∨ p%10+(p+b)%10=13) :
    (p=2 ∧ b=0) ∨ (p=6 ∧ b=1) := by
  omega

private theorem middle_one (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0)
    (image : (p+1)%10+(p+b)%10=4 ∨ (p+1)%10+(p+b)%10=13) :
    (p=1 ∧ b=1) ∨ (p=6 ∧ b=0) := by
  omega

private theorem last_zero (x c : Nat) (hx : x≤18) (hc : c≤1)
    (cut : (x+c)/10=0)
    (image : x%10+(x+c)%10=7 ∨ x%10+(x+c)%10=16) :
    (x=3 ∧ c=1) ∨ (x=8 ∧ c=0) := by
  omega

private theorem last_one (x c : Nat) (hx : x≤18) (hc : c≤1)
    (cut : (x+c)/10=1)
    (image : x%10+(x+c)%10=7 ∨ x%10+(x+c)%10=16) :
    (x=13 ∧ c=1) ∨ (x=18 ∧ c=0) := by
  omega

def Selection (i k p x a b c : Nat) : Prop :=
  (i=0 ∧ k=6 ∧ p=2 ∧ a=0 ∧ b=0 ∧
    ((x=3 ∧ c=1) ∨ (x=8 ∧ c=0))) ∨
  (i=0 ∧ k=6 ∧ p=6 ∧ a=0 ∧ b=1 ∧
    ((x=13 ∧ c=1) ∨ (x=18 ∧ c=0))) ∨
  (i=1 ∧ k=11 ∧ p=1 ∧ a=0 ∧ b=1 ∧
    ((x=13 ∧ c=1) ∨ (x=18 ∧ c=0))) ∨
  (i=1 ∧ k=11 ∧ p=6 ∧ a=0 ∧ b=0 ∧
    ((x=3 ∧ c=1) ∨ (x=8 ∧ c=0)))

/-- Structural source53 refinement. The four source families retain the
three distinct actual53 cut4/cut5/cut6 values. -/
theorem source53_selection (i : Fin 3) (k p x a b c : Nat)
    (hk : k≤18) (hp : p≤18) (hx : x≤18)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (cut3 : (k+a)/10=firstCut i)
    (cut4 : (p+b)/10=a) (cut5 : (x+c)/10=b)
    (fourth : (row54 i k p x c).getD 3 0=3 ∨
      (row54 i k p x c).getD 3 0=12)
    (fifth : (row54 i k p x c).getD 4 0=4 ∨
      (row54 i k p x c).getD 4 0=13)
    (sixth : (row54 i k p x c).getD 5 0=7 ∨
      (row54 i k p x c).getD 5 0=16)
    (lower : i.val=0 → 2≤k) (upper : i.val=1 → k≤14)
    (not_fifteen : i.val≠2) :
    Selection i.val k p x a b c := by
  have fields := row54_fields i k p x c
  rw [cut5,cut4] at fields
  rcases index_cases i with rfl | rfl | rfl
  · change (k+a)/10=0 at cut3
    have image : (row54 0 k p x c).getD 3 0=k%10+(k+a)%10 := fields.1
    rcases five_fourth k a _ hk ha cut3 image fourth with
      ⟨hk1,_,_⟩ | ⟨rfl,rfl,_⟩
    · have bad : 2≤1 := by simpa only [hk1] using lower rfl
      exact False.elim ((by decide : ¬2≤1) bad)
    · have h5 : (row54 0 6 p x c).getD 4 0=p%10+(p+b)%10 :=
        fields.2.1
      rw [h5] at fifth
      rcases middle_zero p b hp hb cut4 fifth with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have h6 : (row54 0 6 2 x c).getD 5 0=x%10+(x+c)%10 :=
          fields.2.2
        rw [h6] at sixth
        exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,last_zero x c hx hc cut5 sixth⟩
      · have h6 : (row54 0 6 6 x c).getD 5 0=x%10+(x+c)%10 :=
          fields.2.2
        rw [h6] at sixth
        exact Or.inr (Or.inl
          ⟨rfl,rfl,rfl,rfl,rfl,last_one x c hx hc cut5 sixth⟩)
  · change (k+a)/10=1 at cut3
    have image : (row54 1 k p x c).getD 3 0=(k+1)%10+(k+a)%10 := fields.1
    rcases ten_fourth k a _ hk ha cut3 image fourth with
      ⟨rfl,rfl,_⟩ | ⟨hk15,_,_⟩
    · have h5 : (row54 1 11 p x c).getD 4 0=(p+1)%10+(p+b)%10 :=
        fields.2.1
      rw [h5] at fifth
      rcases middle_one p b hp hb cut4 fifth with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have h6 : (row54 1 11 1 x c).getD 5 0=x%10+(x+c)%10 :=
          fields.2.2
        rw [h6] at sixth
        exact Or.inr (Or.inr (Or.inl
          ⟨rfl,rfl,rfl,rfl,rfl,last_one x c hx hc cut5 sixth⟩))
      · have h6 : (row54 1 11 6 x c).getD 5 0=x%10+(x+c)%10 :=
          fields.2.2
        rw [h6] at sixth
        exact Or.inr (Or.inr (Or.inr
          ⟨rfl,rfl,rfl,rfl,rfl,last_zero x c hx hc cut5 sixth⟩))
    · have bad : 15≤14 := by simpa only [hk15] using upper rfl
      exact False.elim ((by decide : ¬15≤14) bad)
  · exact False.elim (not_fifteen rfl)

private theorem carry_bounds (u v d : Nat) (hu : u≤18) (hv : v≤18)
    (hd : d≤1) : (v+d)/10≤1 ∧ cut3 u v d≤1 := by
  have hC : (v+d)/10≤1 := by omega
  refine ⟨hC,?_⟩
  unfold cut3
  omega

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

private theorem low3_bound (s t : Nat) (hsrc : Source52 s t) : low3 s t≤1 := by
  rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rcases ht with rfl | rfl | rfl <;> decide
  · rcases ht with rfl | rfl | rfl | rfl <;> decide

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

private theorem five_coordinates (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 4=[12,10,5,6]) :
    (u=3 ∨ u=12) ∧ (v=3 ∨ v=12) := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  have small : row53 s t u v (cut5wide w z f)=[12,10,5,6] := by
    simpa only [wide_four] using hp
  have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,10,5] := by
    simpa only [] using congrArg (List.take 3) small
  have selectedU := five_source_of_image s t u v (cut5wide w z f)
    hsrc hu hv hD h3
  have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
  change (row53 s t u v (cut5wide w z f)).getD 3 0=6 at h4
  rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
  exact ⟨selectedU,five_fourth_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4⟩

private theorem ten_coordinates (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 4=[12,14,10,11]) :
    (u=4 ∨ u=13) ∧ (v=7 ∨ v=16) := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  have small : row53 s t u v (cut5wide w z f)=[12,14,10,11] := by
    simpa only [wide_four] using hp
  have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,14,10] := by
    simpa only [] using congrArg (List.take 3) small
  have selectedU := ten_source_of_image s t u v (cut5wide w z f)
    hsrc hu hv hD h3
  have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
  change (row53 s t u v (cut5wide w z f)).getD 3 0=11 at h4
  rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
  exact ⟨selectedU,ten_fourth_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4⟩

private theorem five_two_lower (u v w z E D L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) (hw : w≤18)
    (hE : E≤1) (hD : D=(w+E)/10) (hL : L≤1)
    (h5 : (w+(v+(u+L)/10)/10)%10+(v+D)%10=2) :
    9≤(z+(w+(v+(u+L)/10)/10)/10)%10+(w+E)%10 := by
  have hDb : D≤1 := by omega
  have hLow : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  rw [hLow] at h5 ⊢
  rcases hv with rfl | rfl
  · have high : 3≤(3+D)%10 := by omega
    omega
  · have hzero : D=0 := by omega
    have hw9 : w=9 := by omega
    have hEzero : E=0 := by omega
    rw [hw9,hEzero]
    omega

theorem five_two_sixth_lower (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,2]) :
    9≤(row53wide s t u v w z f).getD 5 0 := by
  have h4 : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ :=
    five_coordinates s t u v w z f hsrc hu hv hw hz hf h4
  have h5 := take_value _ [12,10,5,6,2] 5 4 (by decide) hp
  rw [wide_fifth] at h5
  rw [wide_sixth]
  exact five_two_lower u v w z ((z+f)/10) (cut5wide w z f)
    (low3 s t) selectedU selectedV hw (by omega) rfl (low3_bound s t hsrc) h5

private theorem ten_six_lower (u v w z E D L : Nat)
    (hu : u=4 ∨ u=13) (hv : v=7 ∨ v=16) (hw : w≤18)
    (hE : E≤1) (hD : D=(w+E)/10) (hL : L≤1)
    (h5 : (w+(v+(u+L)/10)/10)%10+(v+D)%10=6) :
    9≤(z+(w+(v+(u+L)/10)/10)/10)%10+(w+E)%10 := by
  have hDb : D≤1 := by omega
  have hLow : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  rw [hLow] at h5 ⊢
  rcases hv with rfl | rfl
  · have high : 7≤(7+D)%10 := by omega
    omega
  · have hzero : D=0 := by omega
    have hw9 : w=9 := by omega
    have hEzero : E=0 := by omega
    rw [hw9,hEzero]
    omega

theorem ten_six_sixth_lower (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,14,10,11,6]) :
    9≤(row53wide s t u v w z f).getD 5 0 := by
  have h4 : (row53wide s t u v w z f).take 4=[12,14,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ :=
    ten_coordinates s t u v w z f hsrc hu hv hw hz hf h4
  have h5 := take_value _ [12,14,10,11,6] 5 4 (by decide) hp
  rw [wide_fifth] at h5
  rw [wide_sixth]
  exact ten_six_lower u v w z ((z+f)/10) (cut5wide w z f)
    (low3 s t) selectedU selectedV hw (by omega) rfl (low3_bound s t hsrc) h5

private theorem six_tail_source (u v w E D L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) (hw : w≤18)
    (hE : E≤1) (hD : D=(w+E)/10) (hL : L≤1)
    (h5 : (w+(v+(u+L)/10)/10)%10+(v+D)%10=6) :
    w=3 ∨ w=12 := by
  have hDb : D≤1 := by omega
  have dcases : D=0 ∨ D=1 := by omega
  have wq : w/10≤1 := by omega
  have wq1 : (w+1)/10≤1 := by omega
  have wr : w%10+10*(w/10)=w := Nat.mod_add_div w 10
  have wr1 : (w+1)%10+10*((w+1)/10)=w+1 := Nat.mod_add_div (w+1) 10
  have hLow : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  rw [hLow] at h5
  rcases hv with rfl | rfl
  · change w%10+(3+D)%10=6 at h5
    have high : (3+D)%10=3+D := by omega
    rw [high] at h5
    rcases dcases with dzero | doneCarry
    · rw [dzero] at h5 hD
      have upper : w+E≤9 := by omega
      exact Or.inl (by omega)
    · rw [doneCarry] at h5 hD
      have lower : 10≤w+E := by omega
      exact Or.inr (by omega)
  · change (w+1)%10+(12+D)%10=6 at h5
    have high : (12+D)%10=2+D := by omega
    rw [high] at h5
    rcases dcases with dzero | doneCarry
    · rw [dzero] at h5 hD
      have upper : w+E≤9 := by omega
      exact Or.inl (by omega)
    · rw [doneCarry] at h5 hD
      have lower : 10≤w+E := by omega
      exact Or.inr (by omega)

private theorem six_tail_trap (u v w z f L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12)
    (hw : w=3 ∨ w=12) (hz : z≤18) (hf : f≤1) (hL : L≤1)
    (h6 : (z+(w+(v+(u+L)/10)/10)/10)%10+(w+(z+f)/10)%10=13 ∨
      (z+(w+(v+(u+L)/10)/10)/10)%10+(w+(z+f)/10)%10=18) :
    w=3 ∧ z=9 ∧ f=1 := by
  have hLow : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  have hvq : v/10≤1 := by rcases hv with rfl | rfl <;> decide
  have hE : (z+f)/10≤1 := by omega
  have zq : z/10≤1 := by omega
  have zr : z%10+10*(z/10)=z := Nat.mod_add_div z 10
  have zrBound : z%10≤9 := by
    have h := Nat.mod_lt z (by decide : 0<10)
    omega
  have zr1Bound : (z+1)%10≤9 := by
    have h := Nat.mod_lt (z+1) (by decide : 0<10)
    omega
  rw [hLow] at h6
  rcases hw with rfl | rfl
  · have low : (3+v/10)/10=0 := by omega
    have high : (3+(z+f)/10)%10=3+(z+f)/10 := by omega
    rw [low,Nat.add_zero,high] at h6
    have image13 : z%10+(3+(z+f)/10)=13 := by omega
    have remainder : z%10=9 := by omega
    have carry : (z+f)/10=1 := by omega
    have source : z=9 := by omega
    have inlet : f=1 := by omega
    exact ⟨rfl,source,inlet⟩
  · have low : (12+v/10)/10=1 := by omega
    have high : (12+(z+f)/10)%10=2+(z+f)/10 := by omega
    rw [low,high] at h6
    omega

theorem five_six_high_trap (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,6])
    (h6 : (row53wide s t u v w z f).getD 5 0=13 ∨
      (row53wide s t u v w z f).getD 5 0=18) :
    w=3 ∧ z=9 ∧ f=1 ∧ (row53wide s t u v w z f).getD 5 0=13 := by
  have h4 : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ :=
    five_coordinates s t u v w z f hsrc hu hv hw hz hf h4
  have h5 := take_value _ [12,10,5,6,6] 5 4 (by decide) hp
  rw [wide_fifth] at h5
  rw [wide_sixth] at h6
  have selectedW := six_tail_source u v w ((z+f)/10) (cut5wide w z f)
    (low3 s t) selectedU selectedV hw (by omega) rfl (low3_bound s t hsrc) h5
  have chosen := six_tail_trap u v w z f (low3 s t) selectedU selectedV selectedW
    hz hf (low3_bound s t hsrc) h6
  have out : (row53wide s t u v w z f).getD 5 0=13 := by
    rw [wide_sixth,chosen.1,chosen.2.1,chosen.2.2]
    have hL := low3_bound s t hsrc
    omega
  exact ⟨chosen.1,chosen.2.1,chosen.2.2,out⟩

#print axioms sixth_three_source
#print axioms eleven_source
#print axioms row54_fields
#print axioms source53_selection
#print axioms five_two_sixth_lower
#print axioms ten_six_sixth_lower
#print axioms five_six_high_trap
end W20ScalarT240.Terminal56SixFifteenThreeClosed

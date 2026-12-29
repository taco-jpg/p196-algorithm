import P196.W20ScalarT240.Terminal56SixFifthSixClosedAlgebra

namespace W20ScalarT240.Terminal56SixTwelveSixteenSource
open Terminal76Boundary Terminal53IncomingBounds Terminal53Low58Incoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem carry_bounds (u v d : Nat) (hu : u≤18) (hv : v≤18)
    (hd : d≤1) : (v+d)/10≤1 ∧ cut3 u v d≤1 := by
  have hC : (v+d)/10≤1 := by omega
  refine ⟨hC,?_⟩
  unfold cut3
  omega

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

theorem ten_eleven_coordinates (s t u v w z f : Nat)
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
  exact ⟨selectedU,Terminal56SixFifteenThreeClosed.eleven_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4⟩

private theorem index_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem ten_eleven_fifth_lower (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 4=[12,14,10,11]) :
    6≤(row53wide s t u v w z f).getD 4 0 := by
  obtain ⟨_,selectedV⟩ :=
    ten_eleven_coordinates s t u v w z f hsrc hu hv hw hz hf hp
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  rw [wide_fifth]
  have lower : 6≤(v+cut5wide w z f)%10 := by
    rcases selectedV with rfl | rfl <;> omega
  omega

theorem fifth_source (j : Fin 2) (u c : Nat) (hu : u≤18) (hc : c≤1)
    (cut : (u+c)/10=0)
    (image : u%10+(u+c)%10=12+4*j.val) :
    u=6+2*j.val ∧ c=0 := by
  have uj : j.val≤1 := Nat.le_of_lt_succ j.isLt
  have hsum : u+c<10 := by omega
  have hu10 : u<10 := by omega
  rw [Nat.mod_eq_of_lt hu10,Nat.mod_eq_of_lt hsum] at image
  omega

theorem reflected_source (j : Fin 2) (v r L e : Nat)
    (hv : v=3 ∨ v=12) (hr : r≤18) (hL : L≤1) (he : e≤1)
    (image : (r+(v+L)/10)%10+(v+(r+e)/10)%10=6+2*j.val) :
    r=3+2*j.val ∨ r=12+2*j.val := by
  have hj : j.val≤1 := Nat.le_of_lt_succ j.isLt
  have hq : (r+e)/10≤1 := by omega
  have qcases : (r+e)/10=0 ∨ (r+e)/10=1 := by omega
  have rq : r/10≤1 := by omega
  have rq1 : (r+1)/10≤1 := by omega
  have rr : r%10+10*(r/10)=r := Nat.mod_add_div r 10
  have rr1 : (r+1)%10+10*((r+1)/10)=r+1 := Nat.mod_add_div (r+1) 10
  rcases hv with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    have high : (3+(r+e)/10)%10=3+(r+e)/10 := by omega
    rw [low,Nat.add_zero,high] at image
    rcases qcases with qzero | qone
    · have upper : r+e≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤r+e := by omega
      rw [qone] at image
      exact Or.inr (by omega)
  · have low : (12+L)/10=1 := by omega
    have high : (12+(r+e)/10)%10=2+(r+e)/10 := by omega
    rw [low,high] at image
    rcases qcases with qzero | qone
    · have upper : r+e≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤r+e := by omega
      rw [qone] at image
      exact Or.inr (by omega)

def row54five (i : Fin 3) (k p b : Nat) : List Nat :=
  (step 53 (source53 i ++ [k,p]) b).take 5

def row55five (i : Fin 3) (k p b c : Nat) : List Nat :=
  (step 54 (row54five i k p b) c).take 5

theorem row54five_fields (i : Fin 3) (k p b : Nat) :
    (row54five i k p b).getD 3 0=
      (k+lowThree i)%10+(k+(p+b)/10)%10 ∧
    (row54five i k p b).getD 4 0=
      (p+(k+lowThree i)/10)%10+(p+b)%10 := by
  rcases index_cases i with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem middle_zero_twelve (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0) (lower : 2≤p)
    (image : p%10+(p+b)%10=3 ∨ p%10+(p+b)%10=12) :
    p=6 ∧ b=0 := by
  have hsum : p+b<10 := by omega
  have hp10 : p<10 := by omega
  rw [Nat.mod_eq_of_lt hp10,Nat.mod_eq_of_lt hsum] at image
  omega

private theorem middle_zero_sixteen (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0)
    (image : p%10+(p+b)%10=5 ∨ p%10+(p+b)%10=14) :
    (p=2 ∧ b=1) ∨ (p=7 ∧ b=0) := by
  have hsum : p+b<10 := by omega
  have hp10 : p<10 := by omega
  rw [Nat.mod_eq_of_lt hp10,Nat.mod_eq_of_lt hsum] at image
  omega

private theorem middle_one (j : Fin 2) (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0) (lower : 6≤p)
    (image : (p+1)%10+(p+b)%10=3+2*j.val ∨
      (p+1)%10+(p+b)%10=12+2*j.val) :
    j.val=1 ∧ p=6 ∧ b=1 := by
  have hj : j.val≤1 := Nat.le_of_lt_succ j.isLt
  have hsum : p+b<10 := by omega
  have hp9 : p≤9 := by omega
  rw [Nat.mod_eq_of_lt hsum] at image
  have casesP : p≤8 ∨ p=9 := by omega
  rcases casesP with hp8 | hp9eq
  · have pp : p+1<10 := by omega
    rw [Nat.mod_eq_of_lt pp] at image
    omega
  · have hb0 : b=0 := by omega
    rw [hp9eq,hb0] at image
    change 9=3+2*j.val ∨ 9=12+2*j.val at image
    omega

private theorem j_cases (j : Fin 2) : j=0 ∨ j=1 := by
  have h : j.val=0 ∨ j.val=1 := by omega
  exact h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

def Selection (j i k p a b : Nat) : Prop :=
  (j=0 ∧ i=0 ∧ k=6 ∧ p=6 ∧ a=0 ∧ b=0) ∨
  (j=1 ∧ i=0 ∧ k=6 ∧ p=2 ∧ a=0 ∧ b=1) ∨
  (j=1 ∧ i=0 ∧ k=6 ∧ p=7 ∧ a=0 ∧ b=0) ∨
  (j=1 ∧ i=1 ∧ k=11 ∧ p=6 ∧ a=0 ∧ b=1)

theorem source_selection (j : Fin 2) (i : Fin 3) (k p a b : Nat)
    (hk : k≤18) (hp : p≤18) (ha : a≤1) (hb : b≤1)
    (cut3 : (k+a)/10=firstCut i) (cut4 : (p+b)/10=a)
    (fourth : (row54five i k p b).getD 3 0=3 ∨
      (row54five i k p b).getD 3 0=12)
    (fifth : (row54five i k p b).getD 4 0=3+2*j.val ∨
      (row54five i k p b).getD 4 0=12+2*j.val)
    (lower : i.val=0 → 2≤k) (upper : i.val=1 → k≤14)
    (not_fifteen : i.val≠2)
    (lower0 : i.val=0 → k=6 → 2≤p)
    (lower1 : i.val=1 → k=11 → 6≤p) :
    Selection j.val i.val k p a b := by
  have fields := row54five_fields i k p b
  rw [cut4] at fields
  rcases index_cases i with rfl | rfl | rfl
  · change (k+a)/10=0 at cut3
    have image : (row54five 0 k p b).getD 3 0=k%10+(k+a)%10 := fields.1
    rcases five_fourth k a _ hk ha cut3 image fourth with
      ⟨hk1,_,_⟩ | ⟨rfl,rfl,_⟩
    · have bad : 2≤1 := by simpa only [hk1] using lower rfl
      exact False.elim ((by decide : ¬2≤1) bad)
    · have h5 : (row54five 0 6 p b).getD 4 0=p%10+(p+b)%10 := fields.2
      rw [h5] at fifth
      rcases j_cases j with rfl | rfl
      · change p%10+(p+b)%10=3 ∨ p%10+(p+b)%10=12 at fifth
        obtain ⟨rfl,rfl⟩ := middle_zero_twelve p b hp hb cut4 (lower0 rfl rfl) fifth
        exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · change p%10+(p+b)%10=5 ∨ p%10+(p+b)%10=14 at fifth
        rcases middle_zero_sixteen p b hp hb cut4 fifth with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))
  · change (k+a)/10=1 at cut3
    have image : (row54five 1 k p b).getD 3 0=(k+1)%10+(k+a)%10 := fields.1
    rcases ten_fourth k a _ hk ha cut3 image fourth with
      ⟨rfl,rfl,_⟩ | ⟨hk15,_,_⟩
    · have h5 : (row54five 1 11 p b).getD 4 0=(p+1)%10+(p+b)%10 := fields.2
      rw [h5] at fifth
      obtain ⟨hj,rfl,rfl⟩ := middle_one j p b hp hb cut4 (lower1 rfl rfl) fifth
      exact Or.inr (Or.inr (Or.inr ⟨hj,rfl,rfl,rfl,rfl,rfl⟩))
    · have bad : 15≤14 := by simpa only [hk15] using upper rfl
      exact False.elim ((by decide : ¬15≤14) bad)
  · exact False.elim (not_fifteen rfl)

def Rows (j : Nat) (q53 q54 q55 : List Nat) : Prop :=
  (j=0 ∧ q53=[12,10,5,6,6] ∧ q54=[5,1,11,12,12] ∧ q55=[7,6,3,5,6]) ∨
  (j=1 ∧ q53=[12,10,5,6,2] ∧ q54=[5,1,11,12,5] ∧ q55=[7,6,3,5,8]) ∨
  (j=1 ∧ q53=[12,10,5,6,7] ∧ q54=[5,1,11,12,14] ∧ q55=[7,6,3,5,8]) ∨
  (j=1 ∧ q53=[12,14,10,11,6] ∧ q54=[5,10,2,3,14] ∧ q55=[7,6,3,5,8])

theorem rows_of_selection (j : Fin 2) (i : Fin 3) (k p a b : Nat) (c : Fin 2)
    (selected : Selection j.val i.val k p a b) :
    Rows j.val (source53 i ++ [k,p]) (row54five i k p b) (row55five i k p b c.val) := by
  have ccases : c.val=0 ∨ c.val=1 := by omega
  rcases selected with ⟨hj,hi,hk,hp,ha,hb⟩ | ⟨hj,hi,hk,hp,ha,hb⟩ |
    ⟨hj,hi,hk,hp,ha,hb⟩ | ⟨hj,hi,hk,hp,ha,hb⟩
  · have ei : i=(0 : Fin 3) := Fin.ext hi
    apply Or.inl
    refine ⟨hj,?_,?_,?_⟩
    · rw [ei,hk,hp] <;> rfl
    · rw [ei,hk,hp,hb] <;> rfl
    · rcases ccases with hc | hc <;> rw [ei,hk,hp,hb,hc] <;> rfl
  · have ei : i=(0 : Fin 3) := Fin.ext hi
    refine Or.inr (Or.inl ?_)
    refine ⟨hj,?_,?_,?_⟩
    · rw [ei,hk,hp] <;> rfl
    · rw [ei,hk,hp,hb] <;> rfl
    · rcases ccases with hc | hc <;> rw [ei,hk,hp,hb,hc] <;> rfl
  · have ei : i=(0 : Fin 3) := Fin.ext hi
    refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨hj,?_,?_,?_⟩
    · rw [ei,hk,hp] <;> rfl
    · rw [ei,hk,hp,hb] <;> rfl
    · rcases ccases with hc | hc <;> rw [ei,hk,hp,hb,hc] <;> rfl
  · have ei : i=(1 : Fin 3) := Fin.ext hi
    refine Or.inr (Or.inr (Or.inr ?_))
    refine ⟨hj,?_,?_,?_⟩
    · rw [ei,hk,hp] <;> rfl
    · rw [ei,hk,hp,hb] <;> rfl
    · rcases ccases with hc | hc <;> rw [ei,hk,hp,hb,hc] <;> rfl

#print axioms ten_eleven_coordinates
#print axioms ten_eleven_fifth_lower
#print axioms fifth_source
#print axioms reflected_source
#print axioms row54five_fields
#print axioms source_selection
#print axioms rows_of_selection
end W20ScalarT240.Terminal56SixTwelveSixteenSource

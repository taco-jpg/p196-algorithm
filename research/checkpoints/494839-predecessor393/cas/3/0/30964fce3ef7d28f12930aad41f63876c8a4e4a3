import P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra

namespace W20ScalarT240.Terminal56SixFifthSixClosed
open Terminal76Boundary Terminal53IncomingBounds Terminal53Low58Incoming
open Terminal56SixFifteenThreeClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fifth_six_source (u c : Nat) (hu : u≤18) (hc : c≤1)
    (cut : (u+c)/10=0) (image : u%10+(u+c)%10=6) :
    u=3 ∧ c=0 := by
  omega

theorem three_reflection (v u L c : Nat)
    (hv : v=3 ∨ v=12) (hu : u≤18) (hL : L≤1) (hc : c≤1)
    (image : (u+(v+L)/10)%10+(v+(u+c)/10)%10=3) :
    u=0 ∨ (v=12 ∧ u=9 ∧ c=1) := by
  have hC : (u+c)/10≤1 := by omega
  have qcases : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  have uq : u/10≤1 := by omega
  have uq1 : (u+1)/10≤1 := by omega
  have ur : u%10+10*(u/10)=u := Nat.mod_add_div u 10
  have ur1 : (u+1)%10+10*((u+1)/10)=u+1 := Nat.mod_add_div (u+1) 10
  rcases hv with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    have high : (3+(u+c)/10)%10=3+(u+c)/10 := by omega
    rw [low,Nat.add_zero,high] at image
    rcases qcases with qzero | qone
    · have upper : u+c≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · rw [qone] at image
      omega
  · have low : (12+L)/10=1 := by omega
    have high : (12+(u+c)/10)%10=2+(u+c)/10 := by omega
    rw [low,high] at image
    rcases qcases with qzero | qone
    · have upper : u+c≤9 := by omega
      rw [qzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤u+c := by omega
      rw [qone] at image
      have source : u=9 := by omega
      have inlet : c=1 := by omega
      exact Or.inr ⟨rfl,source,inlet⟩

private theorem middle_zero_nozero (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0) (lower : 2≤p)
    (image : p%10+(p+b)%10=0) : False := by
  omega

private theorem middle_zero_nine (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0) (image : p%10+(p+b)%10=9) : p=4 ∧ b=1 := by
  omega

private theorem middle_one_nozero (p b : Nat) (hp : p≤18) (hb : b≤1)
    (cut : (p+b)/10=0) (image : (p+1)%10+(p+b)%10=0) : False := by
  omega

private theorem index_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem source53_selected (i : Fin 3) (k p x a b c e : Nat)
    (hk : k≤18) (hp : p≤18) (ha : a≤1) (hb : b≤1)
    (cut3 : (k+a)/10=firstCut i)
    (cut4 : (p+b)/10=a) (cut5 : (x+c)/10=b)
    (fourth : (row54 i k p x c).getD 3 0=3 ∨
      (row54 i k p x c).getD 3 0=12)
    (small : (row54 i k p x c).getD 4 0=0 ∨
      ((row54 i k p x c).getD 3 0=12 ∧
        (row54 i k p x c).getD 4 0=9 ∧ e=1))
    (lower : i.val=0 → 2≤k) (upper : i.val=1 → k≤14)
    (not_fifteen : i.val≠2) (fifth_lower : i.val=0 → k=6 → 2≤p) :
    i.val=0 ∧ k=6 ∧ p=4 ∧ a=0 ∧ b=1 ∧ e=1 := by
  have fields := row54_fields i k p x c
  rw [cut5,cut4] at fields
  rcases index_cases i with rfl | rfl | rfl
  · change (k+a)/10=0 at cut3
    have image : (row54 0 k p x c).getD 3 0=k%10+(k+a)%10 := fields.1
    rcases five_fourth k a _ hk ha cut3 image fourth with
      ⟨hk1,_,_⟩ | ⟨rfl,rfl,_⟩
    · have bad : 2≤1 := by simpa only [hk1] using lower rfl
      exact False.elim ((by decide : ¬2≤1) bad)
    · have h5 : (row54 0 6 p x c).getD 4 0=p%10+(p+b)%10 := fields.2.1
      rcases small with zero | ⟨_,nine,eOne⟩
      · rw [h5] at zero
        exact False.elim (middle_zero_nozero p b hp hb cut4 (fifth_lower rfl rfl) zero)
      · rw [h5] at nine
        obtain ⟨rfl,rfl⟩ := middle_zero_nine p b hp hb cut4 nine
        exact ⟨rfl,rfl,rfl,rfl,rfl,eOne⟩
  · change (k+a)/10=1 at cut3
    have image : (row54 1 k p x c).getD 3 0=(k+1)%10+(k+a)%10 := fields.1
    rcases ten_fourth k a _ hk ha cut3 image fourth with
      ⟨rfl,rfl,_⟩ | ⟨hk15,_,_⟩
    · have h4 : (row54 1 11 p x c).getD 3 0=3 := fields.1
      have h5 : (row54 1 11 p x c).getD 4 0=(p+1)%10+(p+b)%10 := fields.2.1
      rcases small with zero | ⟨twelve,_,_⟩
      · rw [h5] at zero
        exact False.elim (middle_one_nozero p b hp hb cut4 zero)
      · have bad : 3=12 := h4.symm.trans twelve
        cases bad
    · have bad : 15≤14 := by simpa only [hk15] using upper rfl
      exact False.elim ((by decide : ¬15≤14) bad)
  · exact False.elim (not_fifteen rfl)

theorem sixth_gate (x c d : Nat) (hx : x≤11) (hc : c≤1) (hd : d≤1)
    (cut53 : (x+c)/10=1)
    (cut54 : (x%10+(x+c)%10+d)/10=1) : x=9 ∧ c=1 ∧ d=1 := by
  omega

theorem row54_nine :
    row54 0 6 4 9 1=[5,1,11,12,9,9] := by
  rfl

theorem row55_zero :
    (step 54 [5,1,11,12,9,9] 1).take 6=[7,6,3,5,3,0] := by
  rfl

theorem row56_small (f : Nat) (hf : f≤1) :
    ((step 55 [7,6,3,5,3,0] f).take 6).getD 5 0≤1 := by
  change 0+(0+f)%10≤1
  omega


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


private theorem fifth_lower_scalar (v D r : Nat)
    (hv : v=3 ∨ v=12) (hD : D≤1) : 2≤r+(v+D)%10 := by
  rcases hv with rfl | rfl <;> omega

theorem five_six_fifth_lower (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 4=[12,10,5,6]) :
    2≤(row53wide s t u v w z f).getD 4 0 := by
  obtain ⟨_,selectedV⟩ := five_coordinates s t u v w z f
    hsrc hu hv hw hz hf hp
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  rw [wide_fifth]
  exact fifth_lower_scalar v (cut5wide w z f) _ selectedV hD

private theorem four_tail_source (u v w E L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) (hw : w≤18)
    (hE : E≤1) (hL : L≤1)
    (image : (w+(v+(u+L)/10)/10)%10+(v+(w+E)/10)%10=4) :
    w=1 ∨ w=10 := by
  have hD : (w+E)/10≤1 := by omega
  have dcases : (w+E)/10=0 ∨ (w+E)/10=1 := by omega
  have wq : w/10≤1 := by omega
  have wq1 : (w+1)/10≤1 := by omega
  have wr : w%10+10*(w/10)=w := Nat.mod_add_div w 10
  have wr1 : (w+1)%10+10*((w+1)/10)=w+1 := Nat.mod_add_div (w+1) 10
  have low : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  rw [low] at image
  rcases hv with rfl | rfl
  · change w%10+(3+(w+E)/10)%10=4 at image
    have high : (3+(w+E)/10)%10=3+(w+E)/10 := by omega
    rw [high] at image
    rcases dcases with dzero | doneCarry
    · have upper : w+E≤9 := by omega
      rw [dzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤w+E := by omega
      rw [doneCarry] at image
      exact Or.inr (by omega)
  · change (w+1)%10+(12+(w+E)/10)%10=4 at image
    have high : (12+(w+E)/10)%10=2+(w+E)/10 := by omega
    rw [high] at image
    rcases dcases with dzero | doneCarry
    · have upper : w+E≤9 := by omega
      rw [dzero] at image
      exact Or.inl (by omega)
    · have lower : 10≤w+E := by omega
      rw [doneCarry] at image
      exact Or.inr (by omega)

private theorem four_tail_upper (u v w z E L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) (hw : w=1 ∨ w=10)
    (hE : E≤1) (hL : L≤1) :
    (z+(w+(v+(u+L)/10)/10)/10)%10+(w+E)%10≤11 := by
  have low : (v+(u+L)/10)/10=v/10 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  have hvb : v/10≤1 := by rcases hv with rfl | rfl <;> decide
  rw [low]
  rcases hw with rfl | rfl
  · have hlow : (1+v/10)/10=0 := by omega
    have hhigh : (1+E)%10=1+E := by omega
    rw [hlow,Nat.add_zero,hhigh]
    omega
  · have hlow : (10+v/10)/10=1 := by omega
    have hhigh : (10+E)%10=E := by omega
    rw [hlow,hhigh]
    omega

theorem five_six_four_sixth_upper (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,4]) :
    (row53wide s t u v w z f).getD 5 0≤11 := by
  have h4 : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ := five_coordinates s t u v w z f
    hsrc hu hv hw hz hf h4
  have h5 := take_value _ [12,10,5,6,4] 5 4 (by decide) hp
  rw [wide_fifth] at h5
  have hE : (z+f)/10≤1 := by omega
  have selectedW := four_tail_source u v w ((z+f)/10) (low3 s t)
    selectedU selectedV hw hE (low3_bound s t hsrc) h5
  rw [wide_sixth]
  exact four_tail_upper u v w z ((z+f)/10) (low3 s t)
    selectedU selectedV selectedW hE (low3_bound s t hsrc)

#print axioms fifth_six_source
#print axioms three_reflection
#print axioms source53_selected
#print axioms sixth_gate
#print axioms row54_nine
#print axioms row55_zero
#print axioms row56_small
#print axioms five_six_fifth_lower
#print axioms five_six_four_sixth_upper
end W20ScalarT240.Terminal56SixFifthSixClosed

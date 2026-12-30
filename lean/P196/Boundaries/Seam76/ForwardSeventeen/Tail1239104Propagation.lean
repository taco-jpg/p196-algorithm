import P196.Boundaries.Seam76.ForwardSeventeen.Tail1239104Suffix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! Refined right propagation. The elementary digit-pair bound and append
normalization method are reused from TailFiveNinePropagation; the new
coupled suffix cases are retained through the actual phase15 input. -/

private theorem digit_pair_bound (L H : List Nat)
    (hl : ∀ x ∈ L, x<10) (hh : ∀ x ∈ H, x<10) :
    ∀ x ∈ List.zipWith (· + ·) L H, x≤18 := by
  intro x hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hh b hb
  change a+b=x at hx
  omega

theorem tailFour_314011_suffix (D : List Nat) (hD : ∀ x ∈ D, x≤18) :
    ∃ E, (∀ x ∈ E, x≤18) ∧
      tailFourOut (D ++ [3,14,0,1,1])=E ++ [8,5,1,2,5] := by
  let c := (norm 10 D 0).2
  let e := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) D.reverse 0
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have hlo : norm 10 (D ++ [3,14,0,1,1]) 0=
      ((norm 10 D 0).1 ++ [3+c,4,1,1,1],0) := by
    have cd : (3+c)/10=0 := by omega
    have cm : (3+c)%10=3+c := by omega
    rw [norm_append]
    change ((norm 10 D 0).1 ++ (norm 10 [3,14,0,1,1] c).1,
      (norm 10 [3,14,0,1,1] c).2)=_
    simp [norm,cd,cm]
  have hhi : norm 10 (D ++ [3,14,0,1,1]).reverse 0=
      ([1,1,0,4,4] ++ (norm 10 D.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let L := (norm 10 D 0).1 ++ [3+c]
  let H := (6+e) :: (norm 10 D.reverse 0).1.reverse
  let E := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hL : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) D 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hH : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) D.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨E,digit_pair_bound L H hL hH,?_⟩
  unfold tailFourOut
  rw [hlo,hhi]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4,1,1,1,4]) (l₂' := [4,4,0,1,1]) hlen
  simpa [L,H,E,List.reverse_append,List.append_assoc] using hz

theorem odd85125_suffix (E : List Nat) (hE : ∀ x ∈ E, x≤18) :
    ∃ F z, (∀ x ∈ F, x≤18) ∧ 16≤z ∧ z≤17 ∧
      oddNineOut (E ++ [8,5,1,2,5])=F ++ [z,10,2,4,10] := by
  let c := (norm 10 E 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlo : norm 10 (E ++ [8,5,1,2,5]) 1=
      ((norm 10 E 1).1 ++ [8+c,5,1,2,5],0) := by
    have cd : (8+c)/10=0 := by omega
    have cm : (8+c)%10=8+c := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [8,5,1,2,5] c).1,
      (norm 10 [8,5,1,2,5] c).2)=_
    simp [norm,cd,cm]
  have hhi : (norm 10 (E ++ [8,5,1,2,5]).reverse 0).1.reverse=
      (norm 10 E.reverse 0).1.reverse ++ [8,5,1,2,5] := by
    simp [List.reverse_append,norm_append,norm]
  let F := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 0).1.reverse
  have hF : ∀ x ∈ F, x≤18 := digit_pair_bound _ _
    (norm_digit_lt 10 (by decide) E 1)
    (fun x hx => norm_digit_lt 10 (by decide) E.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨F,16+c,hF,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change F ++ [8+c+8,10,2,4,10]=F ++ [16+c,10,2,4,10]
  rw [show 8+c+8=16+c by omega]

theorem twelve_z1024_suffix (F : List Nat) (z : Nat)
    (hF : ∀ x ∈ F, x≤18) (hz0 : 16≤z) (hz1 : z≤17) :
    ∃ G s, (∀ x ∈ G, x≤18) ∧ 8≤s ∧ s≤9 ∧
      twelveTailTenOut (F ++ [z,10,2,4])=G ++ [s,3,6,5] := by
  let c := (norm 10 F 0).2
  let e := (norm 10 F.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) F 0 hF (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) F.reverse 1
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have hlo : norm 10 (F ++ [z,10,2,4]) 0=
      ((norm 10 F 0).1 ++ [z+c-10,1,3,4],0) := by
    have cd : (z+c)/10=1 := by omega
    have cm : (z+c)%10=z+c-10 := by omega
    rw [norm_append]
    change ((norm 10 F 0).1 ++ (norm 10 [z,10,2,4] c).1,
      (norm 10 [z,10,2,4] c).2)=_
    simp [norm,cd,cm]
  have hhi : norm 10 (F ++ [z,10,2,4]).reverse 1=
      ([5,2,0,z-9] ++ (norm 10 F.reverse 1).1,e) := by
    have zd : (z+1)/10=1 := by omega
    have zm : (z+1)%10=z-9 := by omega
    simp [List.reverse_append,norm_append,norm,zd,zm,e]
  let L := (norm 10 F 0).1 ++ [z+c-10]
  let H := (2+e) :: (norm 10 F.reverse 1).1.reverse
  let G := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hL : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) F 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hH : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) F.reverse 1 x (List.mem_reverse.mp hx)
  refine ⟨G,z-8,digit_pair_bound L H hL hH,by omega,by omega,?_⟩
  unfold twelveTailTenOut
  rw [hlo,hhi]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [1,3,4,0]) (l₂' := [z-9,0,2,5]) hlen
  simpa [L,H,G,List.reverse_append,List.append_assoc,show 1+(z-9)=z-8 by omega] using hz

/-- The two retained suffix coefficients are coupled. Keeping this relation
prevents introducing a false free carry at the next even edge. -/
theorem odd_s365_coupled (G : List Nat) (s : Nat)
    (hG : ∀ x ∈ G, x≤18) (hs0 : 8≤s) (hs1 : s≤9) :
    ∃ H w v, (∀ x ∈ H, x≤18) ∧
      ((16≤w ∧ w≤18 ∧ v=6) ∨ (w=9 ∧ v=7)) ∧
      oddThirteenOut (G ++ [s,3,6,5])=H ++ [w,v,12,10] := by
  let c := (norm 10 G 0).2
  let d := (s+c)/10
  have hc : c≤1 := norm_carry_le_one 10 (by decide) G 0 hG (by decide)
  have hd : d≤1 := by omega
  have dd : (3+d)/10=0 := by omega
  have dm : (3+d)%10=3+d := by omega
  have sd : s/10=0 := by omega
  have sm : s%10=s := by omega
  have hlo : norm 10 (G ++ [s,3,6,5]) 0=
      ((norm 10 G 0).1 ++ [(s+c)%10,3+d,6,5],0) := by
    rw [norm_append]
    change ((norm 10 G 0).1 ++ (norm 10 [s,3,6,5] c).1,
      (norm 10 [s,3,6,5] c).2)=_
    simp [norm,show (s+c)/10=d from rfl,dd,dm]
  have hhi : (norm 10 (G ++ [s,3,6,5]).reverse 0).1.reverse=
      (norm 10 G.reverse 0).1.reverse ++ [s,3,6,5] := by
    simp [List.reverse_append,norm_append,norm,sd,sm]
  let H := List.zipWith (· + ·) (norm 10 G 0).1 (norm 10 G.reverse 0).1.reverse
  have hH : ∀ x ∈ H, x≤18 := digit_pair_bound _ _
    (norm_digit_lt 10 (by decide) G 0)
    (fun x hx => norm_digit_lt 10 (by decide) G.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨H,(s+c)%10+s,6+d,hH,by dsimp only [d]; omega,?_⟩
  unfold oddThirteenOut
  rw [hlo,hhi]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change H ++ [(s+c)%10+s,3+d+3,12,10]=H ++ [(s+c)%10+s,6+d,12,10]
  rw [show 3+d+3=6+d by omega]

theorem fourteen_wv12_suffix (H : List Nat) (w v : Nat)
    (hH : ∀ x ∈ H, x≤18)
    (hcase : (16≤w ∧ w≤18 ∧ v=6) ∨ (w=9 ∧ v=7)) :
    ∃ J p r, (∀ x ∈ J, x≤18) ∧ 13≤p ∧ p≤17 ∧ 9≤r ∧ r≤10 ∧
      fourteenTailTenOut (H ++ [w,v,12])=J ++ [p,r,4] := by
  have hw : w≤18 := by rcases hcase with ⟨_,h,_⟩ | ⟨h,_⟩ <;> omega
  have hv : v≤7 := by rcases hcase with ⟨_,_,h⟩ | ⟨_,h⟩ <;> omega
  let c := (norm 10 H 0).2
  let d := (w+c)/10
  let e := (norm 10 H.reverse (w/10)).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) H 0 hH (by decide)
  have hd : d≤1 := by omega
  have he : e≤1 := norm_carry_le_one 10 (by decide) H.reverse (w/10)
    (fun x hx => hH x (List.mem_reverse.mp hx)) (by omega)
  have vd : (v+d)/10=0 := by omega
  have vm : (v+d)%10=v+d := by omega
  have v1d : (v+1)/10=0 := by omega
  have v1m : (v+1)%10=v+1 := by omega
  have hlo : norm 10 (H ++ [w,v,12]) 0=
      ((norm 10 H 0).1 ++ [(w+c)%10,v+d,2],1) := by
    rw [norm_append]
    change ((norm 10 H 0).1 ++ (norm 10 [w,v,12] c).1,
      (norm 10 [w,v,12] c).2)=_
    simp [norm,show (w+c)/10=d from rfl,vd,vm]
  have hhi : norm 10 (H ++ [w,v,12]).reverse 1=
      ([3,v+1,w%10] ++ (norm 10 H.reverse (w/10)).1,e) := by
    simp [List.reverse_append,norm_append,norm,v1d,v1m,e]
  let L := (norm 10 H 0).1 ++ [(w+c)%10]
  let U := (7+e) :: (norm 10 H.reverse (w/10)).1.reverse
  let J := List.zipWith (· + ·) L U
  have hlen : L.length=U.length := by simp [L,U,norm_length]
  have hL : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) H 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hU : ∀ x ∈ U, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) H.reverse (w/10) x (List.mem_reverse.mp hx)
  have hp0 : 13≤v+d+w%10 := by dsimp only [d]; rcases hcase with h | h <;> omega
  have hp1 : v+d+w%10≤17 := by dsimp only [d]; rcases hcase with h | h <;> omega
  have hr0 : 9≤v+3 := by rcases hcase with h | h <;> omega
  have hr1 : v+3≤10 := by omega
  refine ⟨J,v+d+w%10,v+3,digit_pair_bound L U hL hU,hp0,hp1,hr0,hr1,?_⟩
  unfold fourteenTailTenOut
  rw [hlo,hhi]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [v+d,2,1]) (l₂' := [w%10,v+1,3]) hlen
  simpa [L,U,J,List.reverse_append,List.append_assoc,show 2+(v+1)=v+3 by omega] using hz

#print axioms tailFour_314011_suffix
#print axioms odd85125_suffix
#print axioms twelve_z1024_suffix
#print axioms odd_s365_coupled
#print axioms fourteen_wv12_suffix

end N76FlexibleCaps

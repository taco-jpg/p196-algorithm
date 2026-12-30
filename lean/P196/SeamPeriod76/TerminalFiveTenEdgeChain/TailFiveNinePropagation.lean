import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFiveNineSuffix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem zip_digits_bound (L H : List Nat)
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

theorem tailFour_011_suffix (D : List Nat) (hD : ∀ x ∈ D, x≤18) :
    ∃ E, (∀ x ∈ E, x≤18) ∧ tailFourOut (D ++ [0,1,1])=E ++ [1,2,5] := by
  let c := (norm 10 D 0).2
  let d := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) D.reverse 0
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (D ++ [0,1,1]) 0=((norm 10 D 0).1 ++ [c,1,1],0) := by
    have cd : c/10=0 := by omega
    have cm : c%10=c := by omega
    rw [norm_append]
    change ((norm 10 D 0).1 ++ (norm 10 [0,1,1] c).1,(norm 10 [0,1,1] c).2)=_
    simp [norm,cd,cm]
  have hhigh : norm 10 (D ++ [0,1,1]).reverse 0=
      ([1,1,0] ++ (norm 10 D.reverse 0).1,d) := by
    simp [List.reverse_append,norm_append,norm,d]
  let L := (norm 10 D 0).1 ++ [c]
  let H := (6+d) :: (norm 10 D.reverse 0).1.reverse
  let E := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) D 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) D.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨E,zip_digits_bound L H hld hhd,?_⟩
  unfold tailFourOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [1,1,4]) (l₂' := [0,1,1]) hlen
  simpa [L,H,E,List.reverse_append,List.append_assoc] using hz

theorem odd125_suffix (E : List Nat) (hE : ∀ x ∈ E, x≤18) :
    ∃ F z, (∀ x ∈ F, x≤18) ∧ 2≤z ∧ z≤3 ∧
      oddNineOut (E ++ [1,2,5])=F ++ [z,4,10] := by
  let c := (norm 10 E 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlow : norm 10 (E ++ [1,2,5]) 1=((norm 10 E 1).1 ++ [1+c,2,5],0) := by
    have cd : (1+c)/10=0 := by omega
    have cm : (1+c)%10=1+c := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [1,2,5] c).1,(norm 10 [1,2,5] c).2)=_
    simp [norm,cd,cm]
  have hhigh : (norm 10 (E ++ [1,2,5]).reverse 0).1.reverse=
      (norm 10 E.reverse 0).1.reverse ++ [1,2,5] := by
    simp [List.reverse_append,norm_append,norm]
  let F := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 0).1.reverse
  have hF : ∀ x ∈ F, x≤18 := zip_digits_bound _ _
    (norm_digit_lt 10 (by decide) E 1)
    (fun x hx => norm_digit_lt 10 (by decide) E.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨F,2+c,hF,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlow,hhigh]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change F ++ [1+c+1,4,10]=F ++ [2+c,4,10]
  rw [show 1+c+1=2+c by omega]

theorem twelve_z4_suffix (F : List Nat) (z : Nat)
    (hF : ∀ x ∈ F, x≤18) (hz0 : 2≤z) (hz1 : z≤3) :
    ∃ G, (∀ x ∈ G, x≤18) ∧ twelveTailTenOut (F ++ [z,4])=G ++ [z+4,5] := by
  let c := (norm 10 F 0).2
  let d := (norm 10 F.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) F 0 hF (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) F.reverse 0
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (F ++ [z,4]) 0=((norm 10 F 0).1 ++ [z+c,4],0) := by
    have zd : (z+c)/10=0 := by omega
    have zm : (z+c)%10=z+c := by omega
    rw [norm_append]
    change ((norm 10 F 0).1 ++ (norm 10 [z,4] c).1,(norm 10 [z,4] c).2)=_
    simp [norm,zd,zm]
  have hhigh : norm 10 (F ++ [z,4]).reverse 1=
      ([5,z] ++ (norm 10 F.reverse 0).1,d) := by
    have zd : z/10=0 := by omega
    have zm : z%10=z := by omega
    simp [List.reverse_append,norm_append,norm,zd,zm,d]
  let L := (norm 10 F 0).1 ++ [z+c]
  let H := (2+d) :: (norm 10 F.reverse 0).1.reverse
  let G := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) F 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) F.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨G,zip_digits_bound L H hld hhd,?_⟩
  unfold twelveTailTenOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4,0]) (l₂' := [z,5]) hlen
  simpa [L,H,G,List.reverse_append,List.append_assoc,Nat.add_comm] using hz

theorem odd_zero_small5_tail10 (G : List Nat) (y : Nat)
    (hG : ∀ x ∈ G, x≤18) (hy : y≤8) :
    ∃ H, (∀ x ∈ H, x≤18) ∧ oddThirteenOut (G ++ [y,5])=H ++ [10] := by
  let c := (norm 10 G 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) G 0 hG (by decide)
  have hlow : norm 10 (G ++ [y,5]) 0=((norm 10 G 0).1 ++ [y+c,5],0) := by
    have yd : (y+c)/10=0 := by omega
    have ym : (y+c)%10=y+c := by omega
    rw [norm_append]
    change ((norm 10 G 0).1 ++ (norm 10 [y,5] c).1,(norm 10 [y,5] c).2)=_
    simp [norm,yd,ym]
  have hhigh : (norm 10 (G ++ [y,5]).reverse 0).1.reverse=
      (norm 10 G.reverse 0).1.reverse ++ [y,5] := by
    have yd : y/10=0 := by omega
    have ym : y%10=y := by omega
    simp [List.reverse_append,norm_append,norm,yd,ym]
  let R := List.zipWith (· + ·) (norm 10 G 0).1 (norm 10 G.reverse 0).1.reverse
  let H := R ++ [2*y+c]
  have hR : ∀ x ∈ R, x≤18 := zip_digits_bound _ _
    (norm_digit_lt 10 (by decide) G 0)
    (fun x hx => norm_digit_lt 10 (by decide) G.reverse 0 x (List.mem_reverse.mp hx))
  have hH : ∀ x ∈ H, x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hR x hx
    · have := List.mem_singleton.mp hx
      omega
  refine ⟨H,hH,?_⟩
  unfold oddThirteenOut
  rw [hlow,hhigh]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change R ++ [y+c+y,10]=H ++ [10]
  rw [show y+c+y=2*y+c by omega]
  simp [H]

#print axioms tailFour_011_suffix
#print axioms odd125_suffix
#print axioms twelve_z4_suffix
#print axioms odd_zero_small5_tail10

end N76FlexibleCaps

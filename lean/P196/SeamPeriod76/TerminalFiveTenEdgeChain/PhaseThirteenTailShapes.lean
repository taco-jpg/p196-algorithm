import P196.SeamPeriod76.TerminalFiveTenEdgeChain.PhaseThirteenSmallCaps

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

theorem odd_small_pair_shape (h y : Nat) (D : List Nat)
    (hh0 : 11≤h) (hh1 : h≤12) (hy0 : 1≤y) (hy1 : y≤2)
    (hD : ∀ x ∈ D, x≤18) :
    ∃ R q w, (∀ x ∈ R, x≤18) ∧ 3≤q ∧ q≤6 ∧ 2*y≤w ∧ w≤2*y+1 ∧
      oddNineOut (h :: (D ++ [y,5]))=q :: (R ++ [w,10]) := by
  let c := (norm 10 D 1).2
  let d := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 1 hD (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) D.reverse 0
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (h :: (D ++ [y,5])) 1=
      ((h-9) :: ((norm 10 D 1).1 ++ [y+c,5]),0) := by
    have hd0 : (h+1)/10=1 := by omega
    have hm : (h+1)%10=h-9 := by omega
    have yd : (y+c)/10=0 := by omega
    have ym : (y+c)%10=y+c := by omega
    rw [norm]
    simp only [hd0,hm]
    rw [norm_append]
    change ((h-9) :: ((norm 10 D 1).1 ++ (norm 10 [y,5] c).1),(norm 10 [y,5] c).2)=_
    simp [norm,yd,ym]
  have hhigh : norm 10 (h :: (D ++ [y,5])).reverse 0=
      ([5,y] ++ ((norm 10 D.reverse 0).1 ++ [h-10+d]),1) := by
    have yd : y/10=0 := by omega
    have ym : y%10=y := by omega
    have hd0 : (h+d)/10=1 := by omega
    have hm : (h+d)%10=h-10+d := by omega
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    simp only [norm,norm_append,Nat.add_zero]
    change (5 :: y%10 :: ((norm 10 D.reverse (y/10)).1 ++
      [(h+(norm 10 D.reverse (y/10)).2)%10]),(h+(norm 10 D.reverse (y/10)).2)/10)=_
    rw [yd,ym]
    change (5 :: y :: ((norm 10 D.reverse 0).1 ++ [(h+d)%10]),(h+d)/10)=_
    rw [hd0,hm]
  let R := List.zipWith (· + ·) (norm 10 D 1).1 (norm 10 D.reverse 0).1.reverse
  have hR : ∀ x ∈ R, x≤18 := zip_digits_bound _ _
    (norm_digit_lt 10 (by decide) D 1)
    (fun x hx => norm_digit_lt 10 (by decide) D.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨R,(h-9)+(h-10+d),2*y+c,hR,by omega,by omega,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlow,hhigh]
  simp only [Prod.fst,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.append_assoc]
  rw [List.zipWith_cons_cons,List.zipWith_append (by simp [norm_length])]
  change ((h-9)+(h-10+d)) :: (R ++ [y+c+y,10])=_
  rw [show y+c+y=2*y+c by omega]

theorem twelve_small_head_tail_shape (q w : Nat) (R : List Nat)
    (hq0 : 3≤q) (hq1 : q≤6) (hw0 : 2≤w) (hw1 : w≤5)
    (hR : ∀ x ∈ R, x≤18) :
    ∃ F, (∀ x ∈ F, x≤18) ∧
      twelveTailTenOut (q :: (R ++ [w]))=(q+2) :: (F ++ [w+1]) := by
  let c := (norm 10 R 0).2
  let d := (norm 10 R.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) R 0 hR (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) R.reverse 0
    (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (q :: (R ++ [w])) 0=
      (q :: ((norm 10 R 0).1 ++ [w+c]),0) := by
    have qd : q/10=0 := by omega
    have qm : q%10=q := by omega
    have wd : (w+c)/10=0 := by omega
    have wm : (w+c)%10=w+c := by omega
    rw [norm]
    simp only [Nat.add_zero,qd,qm]
    rw [norm_append]
    change (q :: ((norm 10 R 0).1 ++ [(w+c)%10]),(w+c)/10)=_
    rw [wd,wm]
  have hhigh : norm 10 (q :: (R ++ [w])).reverse 1=
      ((w+1) :: ((norm 10 R.reverse 0).1 ++ [q+d]),0) := by
    have wd : (w+1)/10=0 := by omega
    have wm : (w+1)%10=w+1 := by omega
    have qd : (q+d)/10=0 := by omega
    have qm : (q+d)%10=q+d := by omega
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    simp only [norm,norm_append,wd,wm]
    change ((w+1) :: ((norm 10 R.reverse 0).1 ++ [(q+d)%10]),(q+d)/10)=_
    rw [qd,qm]
  let L := (norm 10 R 0).1 ++ [w+c]
  let H := (q+d) :: (norm 10 R.reverse 0).1.reverse
  let F := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) R 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) R.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨F,zip_digits_bound L H hld hhd,?_⟩
  unfold twelveTailTenOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0]) (l₂' := [w+1]) hlen
  have hz' := congrArg (List.cons (q+2)) hz
  simpa [L,H,F,List.reverse_append,List.append_assoc] using hz'

theorem phase13_after_small_pair (h y : Nat) (D : List Nat)
    (hh0 : 11≤h) (hh1 : h≤12) (hy0 : 1≤y) (hy1 : y≤2)
    (hD : ∀ x ∈ D, x≤18) :
    let Q12 := oddNineOut (h :: (D ++ [y,5]))
    let Q13 := nextSeam 12 Q12
    mwedgeOK 10 (localEdge 13 Q13 (oddThirteenOut Q13))=true := by
  obtain ⟨R,q,w,hR,hq0,hq1,hw0,hw1,hshape⟩ :=
    odd_small_pair_shape h y D hh0 hh1 hy0 hy1 hD
  obtain ⟨F,hF,hnext⟩ := twelve_small_head_tail_shape q w R hq0 hq1 (by omega) (by omega) hR
  have hA : ∀ x ∈ q :: (R ++ [w]), x≤18 := by
    intro x hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact hR x hx
    · omega
  have h12 := phase12_tail10_accepted (q :: (R ++ [w])) hA
  have hn := ((accepted_iff_nextSeam 12 (by decide) _ _).mp h12).2
  simp only [List.cons_append,List.append_assoc,List.nil_append] at hn
  rw [hnext] at hn
  dsimp only
  rw [hshape,← hn]
  exact phase13_small_head_tail_accepted (q+2) (w+1) F (by omega) (by omega) hF

#print axioms odd_small_pair_shape
#print axioms twelve_small_head_tail_shape
#print axioms phase13_after_small_pair

end N76FlexibleCaps

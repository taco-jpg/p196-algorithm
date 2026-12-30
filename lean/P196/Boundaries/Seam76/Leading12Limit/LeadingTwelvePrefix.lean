import P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenBarrier

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem core_leading12 (Z : List Nat) (hZ : ∀ x ∈ Z, x≤18) :
    ∃ D x, 5≤x ∧ x≤6 ∧ tailOutCore 16 5 (12 :: Z)=13 :: x :: D := by
  let e := (norm 10 Z.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) Z.reverse 0
    (fun x hx => hZ x (List.mem_reverse.mp hx)) (by decide)
  have hd : (12+e)/10=1 := by omega
  have hm : (12+e)%10=2+e := by omega
  have hlo : norm 10 (12 :: Z) 1=
      (3 :: (norm 10 Z 1).1,(norm 10 Z 1).2) := rfl
  have hhi : norm 10 (12 :: Z).reverse 0=
      ((norm 10 Z.reverse 0).1 ++ [2+e],1) := by
    rw [List.reverse_cons,norm_append]
    change ((norm 10 Z.reverse 0).1 ++ [(12+e)%10],(12+e)/10)=_
    rw [hd,hm]
  let D := List.zipWith (· + ·)
    ((norm 10 Z 1).1 ++ [5+(norm 10 Z 1).2])
    ((norm 10 Z.reverse 0).1.reverse ++ [5])
  refine ⟨D,5+e,by omega,by omega,?_⟩
  unfold tailOutCore
  rw [hlo,hhi]
  simp [D,List.reverse_append,Nat.add_assoc]
  omega

private theorem tail10_prefix13_middle56 (x : Nat) (D : List Nat)
    (hx0 : 5≤x) (hx1 : x≤6) (hD : ∀ a ∈ D, a≤18) :
    ∃ E, tailTenOut (13 :: x :: D)=12 :: (x+4) :: E := by
  let e := (norm 10 D.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) D.reverse 1
    (fun a ha => hD a (List.mem_reverse.mp ha)) (by decide)
  have xd : (x+1)/10=0 := by omega
  have xm : (x+1)%10=x+1 := by omega
  have ed : (x+e)/10=0 := by omega
  have em : (x+e)%10=x+e := by omega
  have hlo : norm 10 (13 :: x :: D) 1=
      (4 :: (x+1) :: (norm 10 D 0).1,(norm 10 D 0).2) := by
    simp only [norm]
    change (4 :: (x+1)%10 :: (norm 10 D ((x+1)/10)).1,
      (norm 10 D ((x+1)/10)).2)=_
    rw [xd,xm]
  have hhi : norm 10 (13 :: x :: D).reverse 1=
      ((norm 10 D.reverse 1).1 ++ [x+e,3],1) := by
    simp only [List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 D.reverse 1).1 ++ (norm 10 [x,13] e).1,
      (norm 10 [x,13] e).2)=_
    simp [norm,ed,em]
  let E := List.zipWith (· + ·) ((norm 10 D 0).1 ++ [(norm 10 D 0).2])
    ((x+e) :: (norm 10 D.reverse 1).1.reverse)
  refine ⟨E,?_⟩
  unfold tailTenOut
  rw [hlo,hhi]
  simpa [E,List.reverse_append,List.append_assoc] using
    (show (12 :: ((x+1)+3) :: E)=12 :: (x+4) :: E by congr 2 <;> omega)

private theorem odd_nonempty_zero_high (E : List Nat)
    (hE : ∀ x ∈ E, x≤18) (hne : E≠[])
    (hzero : (norm 10 E.reverse 0).2=0) :
    ∃ F q, 1≤q ∧ oddNineOut E=q :: F := by
  cases E with
  | nil => exact False.elim (hne rfl)
  | cons w R =>
    let e := (norm 10 R.reverse 0).2
    have hR : ∀ x ∈ R, x≤18 := fun x hx => hE x (List.mem_cons_of_mem _ hx)
    have he : e≤1 := norm_carry_le_one 10 (by decide) R.reverse 0
      (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
    have hd : (w+e)/10=0 := by
      simpa only [List.reverse_cons,norm_append,norm,Prod.snd] using hzero
    have hm : (w+e)%10=w+e := by omega
    let F := List.zipWith (· + ·) (norm 10 R ((w+1)/10)).1
      (norm 10 R.reverse 0).1.reverse
    refine ⟨F,(w+1)%10+(w+e),by omega,?_⟩
    unfold oddNineOut
    simp only [List.reverse_cons,norm_append,norm,Prod.fst,Prod.snd,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,
      List.nil_append,List.zipWith_cons_cons]
    change ((w+1)%10+(w+e)%10) :: F=_
    rw [hm]

/-- The two possible phase9 prefixes imply a sharp phase10 alternative.
In the [5,9] branch the next coefficient is strictly positive; zero is not
an independently selectable carry-compatible value. -/
theorem odd12_nine_ten_prefix (v : Nat) (E : List Nat)
    (hv0 : 9≤v) (hv1 : v≤10) (hE : ∀ x ∈ E, x≤18) (hne : E≠[]) :
    (∃ F r, r≤2 ∧ oddNineOut (12 :: v :: E)=6 :: r :: F) ∨
      (∃ F q, 1≤q ∧ oddNineOut (12 :: v :: E)=5 :: 9 :: q :: F) := by
  let e := (norm 10 E.reverse 0).2
  let d := (v+e)/10
  have he : e≤1 := norm_carry_le_one 10 (by decide) E.reverse 0
    (fun x hx => hE x (List.mem_reverse.mp hx)) (by decide)
  have vd : (v+1)/10=1 := by omega
  have hd : d≤1 := by dsimp [d]; omega
  have dd : (12+d)/10=1 := by omega
  have dm : (12+d)%10=2+d := by omega
  have hlo : norm 10 (12 :: v :: E) 1=
      (3 :: (v+1)%10 :: (norm 10 E 1).1,(norm 10 E 1).2) := by
    simp only [norm]
    change (3 :: (v+1)%10 :: (norm 10 E ((v+1)/10)).1,
      (norm 10 E ((v+1)/10)).2)=_
    rw [vd]
  have hhi : norm 10 (12 :: v :: E).reverse 0=
      ((norm 10 E.reverse 0).1 ++ [(v+e)%10,2+d],1) := by
    simp only [List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 E.reverse 0).1 ++ (norm 10 [v,12] e).1,
      (norm 10 [v,12] e).2)=_
    simp only [norm]
    change ((norm 10 E.reverse 0).1 ++ [(v+e)%10,(12+d)%10],(12+d)/10)=_
    rw [dd,dm]
  have hform : oddNineOut (12 :: v :: E)=
      (5+d) :: ((v+1)%10+(v+e)%10) :: oddNineOut E := by
    unfold oddNineOut
    rw [hlo,hhi]
    simp only [Prod.fst,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.zipWith_cons_cons]
    rw [show 3+(2+d)=5+d by omega]
  have hd01 : d=0 ∨ d=1 := by omega
  rcases hd01 with hd0 | hd1
  · have hv : v=9 := by dsimp [d] at hd0; omega
    have he0 : e=0 := by dsimp [d] at hd0; omega
    obtain ⟨F,q,hq,hodd⟩ := odd_nonempty_zero_high E hE hne he0
    exact Or.inr ⟨F,q,hq,by simpa only [hd0,hv,he0,hodd] using hform⟩
  · have hr : (v+1)%10+(v+e)%10≤2 := by dsimp [d] at hd1; omega
    exact Or.inl ⟨oddNineOut E,_,hr,by simpa only [hd1] using hform⟩

/-- Actual leading12 seam normalization reaches exactly those two phase10
alternatives. This assertion is independent of the right-boundary choice. -/
theorem leading12_phase10_prefix (Z : List Nat) (hZ : ∀ x ∈ Z, x≤18) :
    let Q := oddNineOut (tailTenOut (tailOutCore 16 5 (12 :: Z)))
    (∃ F r, r≤2 ∧ Q=6 :: r :: F) ∨
      (∃ F q, 1≤q ∧ Q=5 :: 9 :: q :: F) := by
  have hK : ∀ a ∈ 12 :: Z, a≤18 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact hZ a ha
  obtain ⟨D,x,hx0,hx1,hcore⟩ := core_leading12 Z hZ
  have hcoreB := tailOutCore_bounded 16 5 (12 :: Z) (by decide) hK
  have hD : ∀ a ∈ D, a≤18 := by
    intro a ha
    apply hcoreB a
    rw [hcore]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
  obtain ⟨E,hnext⟩ := tail10_prefix13_middle56 x D hx0 hx1 hD
  have h9 := phase9_after_tail5 (12 :: Z) hK
  have h9B := ((accepted_iff_nextSeam 9 (by decide) _ _).mp h9).1.1
  have hE : ∀ a ∈ E, a≤18 := by
    intro a ha
    apply h9B a
    rw [hcore,hnext]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
  have hlen : E.length=Z.length+2 := by
    have hh := congrArg List.length (show tailTenOut (tailOutCore 16 5 (12 :: Z))=12 :: (x+4) :: E by rw [hcore,hnext])
    simp [tailTenOut_length,tailOutCore,norm_length] at hh
    omega
  have hne : E≠[] := by intro h; simp only [h,List.length_nil] at hlen; omega
  have h := odd12_nine_ten_prefix (x+4) E (by omega) (by omega) hE hne
  dsimp only
  rw [hcore,hnext]
  exact h

#print axioms odd12_nine_ten_prefix
#print axioms leading12_phase10_prefix

end N76FlexibleCaps

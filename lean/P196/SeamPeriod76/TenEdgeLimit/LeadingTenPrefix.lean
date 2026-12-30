import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseFourteen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! Exact left prefixes for the existing terminal5 construction.  The
normalizers and accepted-edge bounds are reused; the new information is the
coupled pair of coefficients, rather than an independently chosen carry. -/

private theorem core_leading10 (Z : List Nat) (hZ : ∀ x ∈ Z, x≤18) :
    ∃ D x, 1≤x ∧ x≤2 ∧ tailOutCore 16 5 (10 :: Z)=13 :: x :: D := by
  let e := (norm 10 Z.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) Z.reverse 0
    (fun x hx => hZ x (List.mem_reverse.mp hx)) (by decide)
  have hd : (10+e)/10=1 := by omega
  have hm : (10+e)%10=e := by omega
  have hlo : norm 10 (10 :: Z) 1=
      (1 :: (norm 10 Z 1).1,(norm 10 Z 1).2) := rfl
  have hhi : norm 10 (10 :: Z).reverse 0=
      ((norm 10 Z.reverse 0).1 ++ [e],1) := by
    rw [List.reverse_cons,norm_append]
    change ((norm 10 Z.reverse 0).1 ++ [(10+e)%10],(10+e)/10)=_
    rw [hd,hm]
  let D := List.zipWith (· + ·)
    ((norm 10 Z 1).1 ++ [5+(norm 10 Z 1).2])
    ((norm 10 Z.reverse 0).1.reverse ++ [5])
  refine ⟨D,1+e,by omega,by omega,?_⟩
  unfold tailOutCore
  rw [hlo,hhi]
  simp [D,List.reverse_append]

private theorem tail10_prefix13 (x : Nat) (D : List Nat)
    (hx0 : 1≤x) (hx1 : x≤2) (hD : ∀ a ∈ D, a≤18) :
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

private theorem odd_prefix12 (v : Nat) (E : List Nat)
    (hv0 : 5≤v) (hv1 : v≤6) (hE : ∀ a ∈ E, a≤18) :
    ∃ F q, 11≤q ∧ q≤14 ∧ oddNineOut (12 :: v :: E)=5 :: q :: F := by
  let e := (norm 10 E.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) E.reverse 0
    (fun a ha => hE a (List.mem_reverse.mp ha)) (by decide)
  have vd : (v+1)/10=0 := by omega
  have vm : (v+1)%10=v+1 := by omega
  have ed : (v+e)/10=0 := by omega
  have em : (v+e)%10=v+e := by omega
  have hlo : norm 10 (12 :: v :: E) 1=
      (3 :: (v+1) :: (norm 10 E 0).1,(norm 10 E 0).2) := by
    simp only [norm]
    change (3 :: (v+1)%10 :: (norm 10 E ((v+1)/10)).1,
      (norm 10 E ((v+1)/10)).2)=_
    rw [vd,vm]
  have hhi : norm 10 (12 :: v :: E).reverse 0=
      ((norm 10 E.reverse 0).1 ++ [v+e,2],1) := by
    simp only [List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 E.reverse 0).1 ++ (norm 10 [v,12] e).1,
      (norm 10 [v,12] e).2)=_
    simp [norm,ed,em]
  let F := List.zipWith (· + ·) (norm 10 E 0).1 (norm 10 E.reverse 0).1.reverse
  refine ⟨F,2*v+1+e,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp only [Prod.fst,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.zipWith_cons_cons]
  change 5 :: ((v+1)+(v+e)) :: F=5 :: (2*v+1+e) :: F
  rw [show (v+1)+(v+e)=2*v+1+e by omega]

/-- Every bounded remainder behind the fixed leading10 reaches the exact
phase10 prefix [5,q], with 11≤q≤14. This uses the actual whole-word carries. -/
theorem leading10_phase10_prefix (Z : List Nat) (hZ : ∀ x ∈ Z, x≤18) :
    ∃ F q, 11≤q ∧ q≤14 ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (10 :: Z)))=5 :: q :: F := by
  have hK : ∀ a ∈ 10 :: Z, a≤18 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact hZ a ha
  obtain ⟨D,x,hx0,hx1,hcore⟩ := core_leading10 Z hZ
  have hcoreB := tailOutCore_bounded 16 5 (10 :: Z) (by decide) hK
  have hD : ∀ a ∈ D, a≤18 := by
    intro a ha
    apply hcoreB a
    rw [hcore]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
  obtain ⟨E,hnext⟩ := tail10_prefix13 x D hx0 hx1 hD
  have h9 := phase9_after_tail5 (10 :: Z) hK
  have h9B := ((accepted_iff_nextSeam 9 (by decide) _ _).mp h9).1.1
  have hE : ∀ a ∈ E, a≤18 := by
    intro a ha
    apply h9B a
    rw [hcore,hnext]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
  obtain ⟨F,q,hq0,hq1,hodd⟩ := odd_prefix12 (x+4) E (by omega) (by omega) hE
  exact ⟨F,q,hq0,hq1,by rw [hcore,hnext,hodd]⟩

#print axioms leading10_phase10_prefix

end N76FlexibleCaps

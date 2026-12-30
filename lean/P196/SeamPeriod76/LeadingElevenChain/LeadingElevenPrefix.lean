import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseFourteen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! The four explicit leading coefficients repair the coupled phase15
boundary. All intermediate witnesses come from the complete normalizations. -/

private theorem core_11101210 (R : List Nat) (hR : ∀ x ∈ R, x≤18) :
    ∃ D w, 1≤w ∧ w≤2 ∧
      tailOutCore 16 5 ([11,10,12,10] ++ R)=[13,4,2,6,w] ++ D := by
  let e := (norm 10 R.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) R.reverse 0
    (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  have ed : (10+e)/10=1 := by omega
  have em : (10+e)%10=e := by omega
  have hlo : norm 10 ([11,10,12,10] ++ R) 1=
      ([2,1,3,1] ++ (norm 10 R 1).1,(norm 10 R 1).2) := rfl
  have hhi : norm 10 ([11,10,12,10] ++ R).reverse 0=
      ((norm 10 R.reverse 0).1 ++ [e,3,1,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 R.reverse 0).1 ++ (norm 10 [10,12,10,11] e).1,
      (norm 10 [10,12,10,11] e).2)=_
    simp [norm,ed,em]
  let D := List.zipWith (· + ·) ((norm 10 R 1).1 ++ [5+(norm 10 R 1).2])
    ((norm 10 R.reverse 0).1.reverse ++ [5])
  refine ⟨D,1+e,by omega,by omega,?_⟩
  unfold tailOutCore
  rw [hlo,hhi]
  simp [D,List.reverse_append,List.append_assoc]

private theorem tail10_prefix_13426 (w : Nat) (D : List Nat)
    (hw0 : 1≤w) (hw1 : w≤2) (hD : ∀ x ∈ D, x≤18) :
    ∃ E v, 7≤v ∧ v≤8 ∧
      tailTenOut ([13,4,2,6,w] ++ D)=[12,8,6,8,v] ++ E := by
  let e := (norm 10 D.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) D.reverse 1
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have wd : w/10=0 := by omega
  have wm : w%10=w := by omega
  have ed : (w+e)/10=0 := by omega
  have em : (w+e)%10=w+e := by omega
  have hlo : norm 10 ([13,4,2,6,w] ++ D) 1=
      ([4,5,2,6,w] ++ (norm 10 D 0).1,(norm 10 D 0).2) := by
    simp [norm,wd,wm]
  have hhi : norm 10 ([13,4,2,6,w] ++ D).reverse 1=
      ((norm 10 D.reverse 1).1 ++ [w+e,6,2,4,3],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 D.reverse 1).1 ++ (norm 10 [w,6,2,4,13] e).1,
      (norm 10 [w,6,2,4,13] e).2)=_
    simp [norm,ed,em]
  let E := List.zipWith (· + ·) ((norm 10 D 0).1 ++ [(norm 10 D 0).2])
    ((w+e) :: (norm 10 D.reverse 1).1.reverse)
  refine ⟨E,w+6,by omega,by omega,?_⟩
  unfold tailTenOut
  rw [hlo,hhi]
  simp [E,List.reverse_append,List.append_assoc]

private theorem odd_prefix_12868 (v : Nat) (E : List Nat)
    (hv0 : 7≤v) (hv1 : v≤8) (hE : ∀ x ∈ E, x≤18) :
    ∃ F n, 14≤n ∧ n≤17 ∧
      oddNineOut ([12,8,6,8,v] ++ E)=[5,17,12,16,n] ++ F := by
  let e := (norm 10 E.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) E.reverse 0
    (fun x hx => hE x (List.mem_reverse.mp hx)) (by decide)
  have vd : v/10=0 := by omega
  have vm : v%10=v := by omega
  have ed : (v+e)/10=0 := by omega
  have em : (v+e)%10=v+e := by omega
  have hlo : norm 10 ([12,8,6,8,v] ++ E) 1=
      ([3,9,6,8,v] ++ (norm 10 E 0).1,(norm 10 E 0).2) := by
    simp [norm,vd,vm]
  have hhi : norm 10 ([12,8,6,8,v] ++ E).reverse 0=
      ((norm 10 E.reverse 0).1 ++ [v+e,8,6,8,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 E.reverse 0).1 ++ (norm 10 [v,8,6,8,12] e).1,
      (norm 10 [v,8,6,8,12] e).2)=_
    simp [norm,ed,em]
  let F := List.zipWith (· + ·) (norm 10 E 0).1 (norm 10 E.reverse 0).1.reverse
  refine ⟨F,2*v+e,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp only [Prod.fst,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.zipWith_cons_cons]
  change [5,17,12,16,v+(v+e)] ++ F=[5,17,12,16,2*v+e] ++ F
  rw [show v+(v+e)=2*v+e by omega]

/-- The repaired source begins phase10 with the fixed four coefficients
[5,17,12,16] and a fifth in14..17, for every bounded remainder. -/
theorem leading11_phase10_prefix (R : List Nat) (hR : ∀ x ∈ R, x≤18) :
    ∃ F n, 14≤n ∧ n≤17 ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 ([11,10,12,10] ++ R)))=
        [5,17,12,16,n] ++ F := by
  have hK : ∀ x ∈ [11,10,12,10] ++ R, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · decide
    · exact hR x hx
  obtain ⟨D,w,hw0,hw1,hcore⟩ := core_11101210 R hR
  have hcb := tailOutCore_bounded 16 5 ([11,10,12,10] ++ R) (by decide) hK
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    apply hcb x
    rw [hcore]
    exact List.mem_append_right _ hx
  obtain ⟨E,v,hv0,hv1,hnext⟩ := tail10_prefix_13426 w D hw0 hw1 hD
  have h9 := phase9_after_tail5 ([11,10,12,10] ++ R) hK
  have hb9 := ((accepted_iff_nextSeam 9 (by decide) _ _).mp h9).1.1
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    apply hb9 x
    rw [hcore,hnext]
    exact List.mem_append_right _ hx
  obtain ⟨F,n,hn0,hn1,hodd⟩ := odd_prefix_12868 v E hv0 hv1 hE
  exact ⟨F,n,hn0,hn1,by rw [hcore,hnext,hodd]⟩

#print axioms leading11_phase10_prefix

end N76FlexibleCaps

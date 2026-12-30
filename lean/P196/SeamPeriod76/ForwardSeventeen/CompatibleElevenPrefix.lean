import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseFourteen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! A new leading coefficient family, selected by the proposed earlier
physical connector. The full normalizations use the same elementary prefix
decomposition as LeadingElevenPrefix; no old scalar lemma is claimed anew. -/

private theorem core_111117 (R : List Nat) (hR : ∀ x ∈ R, x≤18) :
    ∃ D a, 15≤a ∧ a≤16 ∧
      tailOutCore 16 5 ([11,11,17] ++ R)=[13,4,4,a] ++ D := by
  let e := (norm 10 R.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) R.reverse 0
    (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  have ed : (17+e)/10=1 := by omega
  have em : (17+e)%10=7+e := by omega
  have hlo : norm 10 ([11,11,17] ++ R) 1=
      ([2,2,8] ++ (norm 10 R 1).1,(norm 10 R 1).2) := rfl
  have hhi : norm 10 ([11,11,17] ++ R).reverse 0=
      ((norm 10 R.reverse 0).1 ++ [7+e,2,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 R.reverse 0).1 ++ (norm 10 [17,11,11] e).1,
      (norm 10 [17,11,11] e).2)=_
    simp [norm,ed,em]
  let D := List.zipWith (· + ·) ((norm 10 R 1).1 ++ [5+(norm 10 R 1).2])
    ((norm 10 R.reverse 0).1.reverse ++ [5])
  refine ⟨D,15+e,by omega,by omega,?_⟩
  unfold tailOutCore
  rw [hlo,hhi]
  simp [D,List.reverse_append,List.append_assoc] <;> omega

private theorem tail10_prefix_1344 (a : Nat) (D : List Nat)
    (ha0 : 15≤a) (ha1 : a≤16) (hD : ∀ x ∈ D, x≤18) :
    ∃ E b, 10≤b ∧ b≤11 ∧
      tailTenOut ([13,4,4,a] ++ D)=[12,8,8,b] ++ E := by
  let e := (norm 10 D.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) D.reverse 1
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have ad : a/10=1 := by omega
  have am : a%10=a-10 := by omega
  have ed : (a+e)/10=1 := by omega
  have em : (a+e)%10=a+e-10 := by omega
  have hlo : norm 10 ([13,4,4,a] ++ D) 1=
      ([4,5,4,a-10] ++ (norm 10 D 1).1,(norm 10 D 1).2) := by
    simp [norm,ad,am]
  have hhi : norm 10 ([13,4,4,a] ++ D).reverse 1=
      ((norm 10 D.reverse 1).1 ++ [a+e-10,5,4,3],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 D.reverse 1).1 ++ (norm 10 [a,4,4,13] e).1,
      (norm 10 [a,4,4,13] e).2)=_
    simp [norm,ed,em]
  let E := List.zipWith (· + ·) ((norm 10 D 1).1 ++ [(norm 10 D 1).2])
    ((a+e-10) :: (norm 10 D.reverse 1).1.reverse)
  refine ⟨E,a-5,by omega,by omega,?_⟩
  unfold tailTenOut
  rw [hlo,hhi]
  simp only [Prod.fst,Prod.snd,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.zipWith_cons_cons]
  change [12,8,8,a-10+5] ++ E=[12,8,8,a-5] ++ E
  rw [show a-10+5=a-5 by omega]

private theorem odd_prefix_1288 (b : Nat) (E : List Nat)
    (hb0 : 10≤b) (hb1 : b≤11) (hE : ∀ x ∈ E, x≤18) :
    ∃ F n, n≤3 ∧
      oddNineOut ([12,8,8,b] ++ E)=[5,17,17,n] ++ F := by
  let e := (norm 10 E.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) E.reverse 0
    (fun x hx => hE x (List.mem_reverse.mp hx)) (by decide)
  have bd : b/10=1 := by omega
  have bm : b%10=b-10 := by omega
  have ed : (b+e)/10=1 := by omega
  have em : (b+e)%10=b+e-10 := by omega
  have hlo : norm 10 ([12,8,8,b] ++ E) 1=
      ([3,9,8,b-10] ++ (norm 10 E 1).1,(norm 10 E 1).2) := by
    simp [norm,bd,bm]
  have hhi : norm 10 ([12,8,8,b] ++ E).reverse 0=
      ((norm 10 E.reverse 0).1 ++ [b+e-10,9,8,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 E.reverse 0).1 ++ (norm 10 [b,8,8,12] e).1,
      (norm 10 [b,8,8,12] e).2)=_
    simp [norm,ed,em]
  let F := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 0).1.reverse
  refine ⟨F,b-10+(b+e-10),by omega,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp [F,List.reverse_append]

/-- Selecting the third coefficient17 in the earlier-compatible prefix
[11,11,17] forces the actual phase10 prefix [5,17,17], for any bounded rest. -/
theorem compatible11_phase10_prefix (R : List Nat) (hR : ∀ x ∈ R, x≤18) :
    ∃ F n, n≤3 ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 ([11,11,17] ++ R)))=
        [5,17,17,n] ++ F := by
  have hK : ∀ x ∈ [11,11,17] ++ R, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · exact hR x hx
  obtain ⟨D,a,ha0,ha1,hcore⟩ := core_111117 R hR
  have hcb := tailOutCore_bounded 16 5 ([11,11,17] ++ R) (by decide) hK
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    apply hcb x
    rw [hcore]
    exact List.mem_append_right _ hx
  obtain ⟨E,b,hb0,hb1,hnext⟩ := tail10_prefix_1344 a D ha0 ha1 hD
  have h9 := phase9_after_tail5 ([11,11,17] ++ R) hK
  have hb9 := ((accepted_iff_nextSeam 9 (by decide) _ _).mp h9).1.1
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    apply hb9 x
    rw [hcore,hnext]
    exact List.mem_append_right _ hx
  obtain ⟨F,n,hn,hodd⟩ := odd_prefix_1288 b E hb0 hb1 hE
  exact ⟨F,n,hn,by rw [hcore,hnext,hodd]⟩

#print axioms compatible11_phase10_prefix

end N76FlexibleCaps

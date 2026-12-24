import P196.Boundaries.Seam76.ForwardSeventeen.CompatibleElevenAssembly

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! A longer right suffix for the phase17 boundary. The three normalization
decompositions refine TailFiveNineSuffix; existing acceptance and suffix
bounds are reused rather than reproved. -/

theorem mid1239104_phase10_suffix (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ D, (∀ x ∈ D, x≤18) ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1,2,3,9,10,4])))=
        D ++ [3,14,0,1,1,4] := by
  let a := (norm 10 A 1).2
  let e := (norm 10 A.reverse 0).2
  have ha : a≤1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlowA : norm 10 (A ++ [1,2,3,9,10,4]) 1=
      ((norm 10 A 1).1 ++ [1+a,2,3,9,0,5],0) := by
    have ad : (1+a)/10=0 := by omega
    have am : (1+a)%10=1+a := by omega
    rw [norm_append]
    change ((norm 10 A 1).1 ++ (norm 10 [1,2,3,9,10,4] a).1,
      (norm 10 [1,2,3,9,10,4] a).2)=_
    simp [norm,ad,am]
  have hhighA : norm 10 (A ++ [1,2,3,9,10,4]).reverse 0=
      ([4,0,0,4,2,1] ++ (norm 10 A.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  let B := (12+e) :: R
  have hcore : tailOutCore 16 5 (A ++ [1,2,3,9,10,4])=
      B ++ [2+a,4,7,9,0,9,10] := by
    unfold tailOutCore
    rw [hlowA,hhighA]
    have hl : (norm 10 A 1).1.length=(norm 10 A.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc,Nat.add_zero]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [1+a+1,4,7,9,0,9,10])=B ++ [2+a,4,7,9,0,9,10]
    rw [show 6+(6+e)=12+e by omega,show 1+a+1=2+a by omega]
    rfl
  have hK : ∀ x ∈ A ++ [1,2,3,9,10,4], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA x hx
    all_goals decide
  have hcoreB := tailOutCore_bounded 16 5 _ (by decide) hK
  have hB : ∀ x ∈ B, x≤18 := by
    intro x hx
    apply hcoreB x
    rw [hcore]
    exact List.mem_append_left _ hx
  let b := (norm 10 B 1).2
  let f := (norm 10 B.reverse 0).2
  have hb : b≤1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hf : f≤1 := norm_carry_le_one 10 (by decide) B.reverse 0
    (fun x hx => hB x (List.mem_reverse.mp hx)) (by decide)
  have hlowB : norm 10 (B ++ [2+a,4,7,9,0,9,10]) 1=
      ((norm 10 B 1).1 ++ [2+a+b,4,7,9,0,9,0],1) := by
    have bd : (2+a+b)/10=0 := by omega
    have bm : (2+a+b)%10=2+a+b := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [2+a,4,7,9,0,9,10] b).1,
      (norm 10 [2+a,4,7,9,0,9,10] b).2)=_
    simp [norm,bd,bm]
  have hhighB : norm 10 (B ++ [2+a,4,7,9,0,9,10]).reverse 1=
      ([1,0,1,9,7,4,2+a] ++ (norm 10 B.reverse 0).1,f) := by
    have ad : (2+a)/10=0 := by omega
    have am : (2+a)%10=2+a := by omega
    simp [List.reverse_append,norm_append,norm,ad,am,f]
  let L := (norm 10 B 1).1 ++ [2+a+b]
  let H := (7+f) :: (norm 10 B.reverse 0).1.reverse
  let E := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hmiddle : tailTenOut (B ++ [2+a,4,7,9,0,9,10])=
      E ++ [6+a,11,16,9,10,0,2] := by
    unfold tailTenOut
    rw [hlowB,hhighB]
    have hz := List.zipWith_append (f := fun u v : Nat => u+v)
      (l₁' := [4,7,9,0,9,0,1]) (l₂' := [2+a,4,7,9,1,0,1]) hlen
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hz
    rw [show 4+(2+a)=6+a by omega] at hz
    simpa [L,H,E,List.reverse_append,List.append_assoc] using hz
  have h9 := phase9_after_tail5 (A ++ [1,2,3,9,10,4]) hK
  have h9b := ((accepted_iff_nextSeam 9 (by decide) _ _).mp h9).1.1
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    apply h9b x
    rw [hcore,hmiddle]
    exact List.mem_append_left _ hx
  let c := (norm 10 E 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlowE : norm 10 (E ++ [6+a,11,16,9,10,0,2]) 1=
      ((norm 10 E 1).1 ++ [6+a+c,1,7,0,1,1,2],0) := by
    have ad : (6+a+c)/10=0 := by omega
    have am : (6+a+c)%10=6+a+c := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [6+a,11,16,9,10,0,2] c).1,
      (norm 10 [6+a,11,16,9,10,0,2] c).2)=_
    simp [norm,ad,am]
  have hhighE : (norm 10 (E ++ [6+a,11,16,9,10,0,2]).reverse 0).1.reverse=
      (norm 10 E.reverse 0).1.reverse ++ [7+a,2,7,0,0,0,2] := by
    have ad : (6+a+1)/10=0 := by omega
    have am : (6+a+1)%10=7+a := by omega
    simp [List.reverse_append,norm_append,norm,ad,am]
  let F := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 0).1.reverse
  let D := F ++ [13+2*a+c]
  have hnew : oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1,2,3,9,10,4])))=
      D ++ [3,14,0,1,1,4] := by
    rw [hcore,hmiddle]
    unfold oddNineOut
    rw [hlowE,hhighE]
    simp only [Prod.fst]
    rw [List.zipWith_append (by simp [norm_length])]
    change F ++ [6+a+c+(7+a),3,14,0,1,1,4]=D ++ [3,14,0,1,1,4]
    rw [show 6+a+c+(7+a)=13+2*a+c by omega]
    simp [D]
  have hA12 : ∀ x ∈ A ++ [1,2], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hA x hx
    · decide
    · decide
  obtain ⟨J,hJ,hprior⟩ := mid39104_phase10_suffix (A ++ [1,2]) hA12
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hprior
  have hDj : D ++ [3,14]=J := by
    exact List.append_cancel_right (show (D ++ [3,14]) ++ [0,1,1,4]=J ++ [0,1,1,4] from
      by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hnew.symm.trans hprior)
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    apply hJ x
    rw [← hDj]
    exact List.mem_append_left _ hx
  exact ⟨D,hD,hnew⟩

#print axioms mid1239104_phase10_suffix

end N76FlexibleCaps

import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFiveTenFourSuffix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- The existing phase10 terminal4 acceptance is reused directly. The new
content is its exact successor shape when the preceding pair is [r,1]. -/
theorem phase10_pair1_4_next (h r : Nat) (P : List Nat)
    (hh0 : 5≤h) (hh1 : h≤6) (hr : r≤3) (hP : ∀ x ∈ P, x≤18) :
    ∃ D, D.length=P.length+1 ∧ (∀ x ∈ D, x≤18) ∧
      mwedgeOK 10 (localEdge 10 (h :: (P ++ [r,1,4]))
        ((h+6) :: (D ++ [r+1,5])))=true ∧
      nextSeam 10 (h :: (P ++ [r,1,4]))=(h+6) :: (D ++ [r+1,5]) := by
  let c := (norm 10 P 0).2
  let d := (norm 10 P.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) P.reverse 0
    (fun x hx => hP x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (h :: (P ++ [r,1])) 0=
      (h :: ((norm 10 P 0).1 ++ [r+c,1]),0) := by
    have hdiv : h/10=0 := by omega
    have hmod : h%10=h := by omega
    have rdiv : (r+c)/10=0 := by omega
    have rmod : (r+c)%10=r+c := by omega
    rw [norm]
    simp only [Nat.add_zero,hdiv,hmod]
    rw [norm_append]
    change (h :: ((norm 10 P 0).1 ++ (norm 10 [r,1] c).1),(norm 10 [r,1] c).2)=_
    simp [norm,rdiv,rmod]
  have hhigh : norm 10 (h :: (P ++ [r,1])).reverse 0=
      ([1,r] ++ ((norm 10 P.reverse 0).1 ++ [h+d]),0) := by
    have rdiv : r/10=0 := by omega
    have rmod : r%10=r := by omega
    have hdiv : (h+d)/10=0 := by omega
    have hmod : (h+d)%10=h+d := by omega
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    simp only [norm,norm_append,Nat.add_zero]
    change (1 :: r%10 :: ((norm 10 P.reverse (r/10)).1 ++
      [(h+(norm 10 P.reverse (r/10)).2)%10]),(h+(norm 10 P.reverse (r/10)).2)/10)=_
    rw [rdiv,rmod]
    change (1 :: r :: ((norm 10 P.reverse 0).1 ++ [(h+d)%10]),(h+d)/10)=_
    rw [hdiv,hmod]
  let L := (norm 10 P 0).1 ++ [r+c]
  let H := (h+d) :: (norm 10 P.reverse 0).1.reverse
  let D := List.zipWith (· + ·) L H
  have hL : L.length=P.length+1 := by simp [L,norm_length]
  have hH : H.length=P.length+1 := by simp [H,norm_length]
  have hDlen : D.length=P.length+1 := by simp [D,hL,hH]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) P 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) P.reverse 0 x (List.mem_reverse.mp hx)
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) L H at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := hld a ha
    have hb' := hhd b hb
    change a+b=x at hx
    omega
  have hform : tailFourOut (h :: (P ++ [r,1]))=(h+6) :: (D ++ [r+1,5]) := by
    unfold tailFourOut
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [1,4]) (l₂' := [r,1]) (hL.trans hH.symm)
    have hz' := congrArg (List.cons (h+6)) hz
    simpa [L,H,D,List.reverse_append,List.append_assoc,Nat.add_comm] using hz'
  have hC : ∀ x ∈ h :: (P ++ [r,1]), x≤18 := by
    intro x hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl
    · omega
    · exact hP x hx
    · omega
    · decide
  have he := phase10_tail4_accepted (h :: (P ++ [r,1])) hC
  rw [hform] at he
  simp only [List.cons_append,List.append_assoc] at he
  exact ⟨D,hDlen,hD,he,((accepted_iff_nextSeam 10 (by decide) _ _).mp he).2.symm⟩

#print axioms phase10_pair1_4_next

end N76FlexibleCaps

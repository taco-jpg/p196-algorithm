import P196.Boundaries.Seam76.ForwardSeventeen.Tail1239104Actual

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem append12_bound (C : List Nat) (hC : ∀ x ∈ C, x≤18) :
    ∀ x ∈ C ++ [1,2], x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | rfl | rfl
  · exact hC x hx
  · decide
  · decide

/-- The refined source has a complete phase17 successor input beginning3
and ending0 or1. Both facts concern the same actual normalized word. -/
theorem compatible11_phase17_source (C : List Nat) (hC : ∀ x ∈ C, x≤18) :
    let K := compatibleElevenMiddle (C ++ [1,2])
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    let Q17 := nextSeam 16 (nextSeam 15 Q15)
    ∃ R z, (∀ x ∈ R, x≤18) ∧ z≤1 ∧ Q17=3 :: (R ++ [z]) := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle (C ++ [1,2]))))
  let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
  let Q15 := nextSeam 14 (oddThirteenOut Q13)
  let Q16 := nextSeam 15 Q15
  let Q17 := nextSeam 16 Q16
  have hB := append12_bound C hC
  obtain ⟨A,q,hq0,hq1,hA,hsource⟩ := compatible11_phase15_source (C ++ [1,2]) hB
  change Q15=[11,9,q] ++ A at hsource
  have he15 := phase15_high_third_accepted q A hq0 (by omega) hA
  have hn15 := ((accepted_iff_nextSeam 15 (by decide) _ _).mp he15).2
  obtain ⟨T,hQ16⟩ : ∃ T, Q16=0 :: T := by
    change ∃ T, nextSeam 15 Q15=0 :: T
    rw [hsource,← hn15]
    exact ⟨_,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h16⟩ := compatible11_ten_original_edges (C ++ [1,2]) hB
  have b16 := ((accepted_iff_nextSeam 16 (by decide) _ _).mp h16).1.1
  change ∀ x ∈ Q16, x≤18 at b16
  have hT : ∀ x ∈ T, x≤18 := by
    intro x hx
    apply b16 x
    rw [hQ16]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨S,hhead⟩ := phase16_zero_head T hT
  have hQ17 : Q17=3 :: S := by
    change nextSeam 16 Q16=_
    rw [hQ16,hhead]
  have hAC : ∀ x ∈ [11,11,17] ++ C, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · exact hC x hx
  obtain ⟨E,z,hE,hz,hraw⟩ := suffix1239104_phase17_tail ([11,11,17] ++ C) hAC
  have htail : Q17=E ++ [z] := by
    simpa only [Q17,Q16,Q15,Q13,Q10,compatibleElevenMiddle,
      List.append_assoc,List.cons_append,List.nil_append] using hraw
  have hsame : 3 :: S=E ++ [z] := hQ17.symm.trans htail
  change ∃ R z, (∀ x ∈ R, x≤18) ∧ z≤1 ∧ Q17=3 :: (R ++ [z])
  cases E with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hsame
    change 3=z at hh
    omega
  | cons a E =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hsame
    change 3=a at hh
    subst a
    exact ⟨E,z,(fun x hx => hE x (List.mem_cons_of_mem _ hx)),hz,htail⟩

private theorem compatible_refined_phase17 (C : List Nat) (hC : ∀ x ∈ C, x≤18) :
    let K := compatibleElevenMiddle (C ++ [1,2])
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    let Q17 := nextSeam 16 (nextSeam 15 Q15)
    mwedgeOK 10 (localEdge 17 Q17 (nextSeam 17 Q17))=true := by
  obtain ⟨R,z,hR,hz,hform⟩ := compatible11_phase17_source C hC
  dsimp only
  rw [hform]
  have hbL : ∀ x ∈ 3 :: R, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hR x hx
  have hbH : ∀ x ∈ z :: R.reverse, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hR x (List.mem_reverse.mp hx)
  have hQ : ∀ x ∈ 3 :: (R ++ [z]), x≤18 := by
    intro x hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · decide
    · exact hR x hx
    · omega
  have cl := norm_carry_le_one 10 (by decide) (3 :: R) 1 hbL (by decide)
  have cr := norm_carry_le_one 10 (by decide) (z :: R.reverse) 0 hbH (by decide)
  have hlo : (norm 10 (3 :: (R ++ [z])) 1).2=0 := by
    change (norm 10 ((3 :: R) ++ [z]) 1).2=0
    rw [norm_append]
    change (z+(norm 10 (3 :: R) 1).2)/10=0
    omega
  have hhi : (norm 10 (3 :: (R ++ [z])).reverse 0).2=0 := by
    have hrev : (3 :: (R ++ [z])).reverse=(z :: R.reverse) ++ [3] := by
      simp [List.reverse_append]
    rw [hrev,norm_append]
    change (3+(norm 10 (z :: R.reverse) 0).2)/10=0
    omega
  have he17 := phase17_actual_zeros_accepted _ hQ hlo hhi
  have hn17 := ((accepted_iff_nextSeam 17 (by decide) _ _).mp he17).2
  rw [← hn17]
  exact he17

/-- Eleven original checks7..17 with every complete word shared at its
junction. The only new source restriction is the retained right pair1,2. -/
theorem compatible11_eleven_original_edges (C : List Nat) (hC : ∀ x ∈ C, x≤18) :
    let K := compatibleElevenMiddle (C ++ [1,2])
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    let Q15 := nextSeam 14 Q14
    let Q16 := nextSeam 15 Q15
    let Q17 := nextSeam 16 Q16
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 Q15)=true ∧
      mwedgeOK 10 (localEdge 15 Q15 Q16)=true ∧
      mwedgeOK 10 (localEdge 16 Q16 Q17)=true ∧
      mwedgeOK 10 (localEdge 17 Q17 (nextSeam 17 Q17))=true := by
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ :=
    compatible11_ten_original_edges (C ++ [1,2]) (append12_bound C hC)
  exact ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,compatible_refined_phase17 C hC⟩

theorem compatible11_eleven_width18 (C : List Nat) (hC : ∀ x ∈ C, x≤18)
    (hlen : C.length=6) :
    let K := compatibleElevenMiddle (C ++ [1,2])
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    let Q15 := nextSeam 14 Q14
    let Q16 := nextSeam 15 Q15
    let Q17 := nextSeam 16 Q16
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ Q13.length=18 ∧ Q14.length=18 ∧
      Q15.length=18 ∧ Q16.length=18 ∧ Q17.length=18 ∧ (nextSeam 17 Q17).length=18 := by
  have hB := append12_bound C hC
  have hlenB : (C ++ [1,2]).length=8 := by simp [hlen]
  obtain ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17⟩ :=
    compatible11_ten_width18 (C ++ [1,2]) hB hlenB
  have h17 := compatible_refined_phase17 C hC
  have w18 := (accepted_width_eq 17 (by decide) _ _ h17).trans w17
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18⟩

#print axioms compatible11_phase17_source
#print axioms compatible11_eleven_original_edges
#print axioms compatible11_eleven_width18

end N76FlexibleCaps

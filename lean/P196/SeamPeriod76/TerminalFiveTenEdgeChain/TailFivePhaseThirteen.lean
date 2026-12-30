import P196.SeamPeriod76.TerminalFiveTenEdgeChain.PhaseThirteenTailShapes

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

theorem tailFour_r1_suffix (D : List Nat) (r : Nat)
    (hD : ∀ x ∈ D, x≤18) (hr : r≤1) :
    ∃ E, (∀ x ∈ E, x≤18) ∧ tailFourOut (D ++ [r,1])=E ++ [r+1,5] := by
  let c := (norm 10 D 0).2
  let d := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have hd : d≤1 := norm_carry_le_one 10 (by decide) D.reverse 0
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (D ++ [r,1]) 0=((norm 10 D 0).1 ++ [r+c,1],0) := by
    have rd : (r+c)/10=0 := by omega
    have rm : (r+c)%10=r+c := by omega
    rw [norm_append]
    change ((norm 10 D 0).1 ++ (norm 10 [r,1] c).1,(norm 10 [r,1] c).2)=_
    simp [norm,rd,rm]
  have hhigh : norm 10 (D ++ [r,1]).reverse 0=
      ([1,r] ++ (norm 10 D.reverse 0).1,d) := by
    have rd : r/10=0 := by omega
    have rm : r%10=r := by omega
    simp [List.reverse_append,norm_append,norm,rd,rm,d]
  let L := (norm 10 D 0).1 ++ [r+c]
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
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) L H at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := hld a ha
    have hb' := hhd b hb
    change a+b=x at hx
    omega
  refine ⟨E,hE,?_⟩
  unfold tailFourOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [1,4]) (l₂' := [r,1]) hlen
  simpa [L,H,E,List.reverse_append,List.append_assoc,Nat.add_comm] using hz

/-- The actual zero prefix exit narrows the previously exposed suffix
coefficient and supplies original phase13. Earlier six edges are unchanged. -/
theorem tail5repair_phase13_accepted (U : List Nat) (hU : ∀ x ∈ U, x≤18)
    (hzero : (norm 10 (10 :: U) 1).2=0) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (tail5RepairMiddle U)))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    mwedgeOK 10 (localEdge 13 Q13 (oddThirteenOut Q13))=true := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (tail5RepairMiddle U)))
  let Q11 := nextSeam 10 Q10
  obtain ⟨B,h,r,hB,hh0,hh1,hr,h10,hleft⟩ := tail5repair_phase10_next_shape U hU
  have hhead : 11≤Q11.headD 0 ∧ Q11.headD 0≤12 := by
    change 11≤(nextSeam 10 Q10).headD 0 ∧ (nextSeam 10 Q10).headD 0≤12
    change nextSeam 10 Q10=h :: (B ++ [r+1,5]) at hleft
    simp only [hleft,List.headD_cons]
    exact ⟨hh0,hh1⟩
  have hA : ∀ x ∈ 10 :: U, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  obtain ⟨D,d,hD,hd,hQ10⟩ := mid104_phase10_carry_suffix (10 :: U) hA
  rw [hzero] at hQ10
  simp only [Nat.mul_zero,Nat.zero_add] at hQ10
  change Q10=D ++ [d,1,4] at hQ10
  obtain ⟨E,hE,hform⟩ := tailFour_r1_suffix D d hD hd
  have hC : ∀ x ∈ D ++ [d,1], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hD x hx
    · omega
    · decide
  have h10' := phase10_tail4_accepted (D ++ [d,1]) hC
  have hn := ((accepted_iff_nextSeam 10 (by decide) _ _).mp h10').2
  simp only [List.append_assoc] at hn
  rw [hform] at hn
  have hright : Q11=E ++ [d+1,5] := by
    change nextSeam 10 Q10=_
    rw [hQ10]
    exact hn.symm
  cases E with
  | nil =>
    rw [hright] at hhead
    change 11≤d+1 ∧ d+1≤12 at hhead
    omega
  | cons q P =>
    have hq : 11≤q ∧ q≤12 := by
      simpa only [hright,List.cons_append,List.headD_cons] using hhead
    have hP : ∀ x ∈ P, x≤18 := by
      intro x hx
      exact hE x (List.mem_cons_of_mem _ hx)
    dsimp only
    change mwedgeOK 10 (localEdge 13 (nextSeam 12 (oddNineOut Q11))
      (oddThirteenOut (nextSeam 12 (oddNineOut Q11))))=true
    rw [hright]
    exact phase13_after_small_pair q (d+1) P hq.1 hq.2 (by omega) (by omega) hP

theorem tail5repair_seven_original_edges (U : List Nat) (hU : ∀ x ∈ U, x≤18)
    (hzero : (norm 10 (10 :: U) 1).2=0) :
    let K := tail5RepairMiddle U
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 (oddThirteenOut Q13))=true := by
  obtain ⟨h7,h8,h9,h10,h11,h12⟩ := tail5repair_six_original_edges U hU
  exact ⟨h7,h8,h9,h10,h11,h12,tail5repair_phase13_accepted U hU hzero⟩

theorem tail5repair_seven_width18 (U : List Nat) (hU : ∀ x ∈ U, x≤18)
    (hlen : U.length=12) (hzero : (norm 10 (10 :: U) 1).2=0) :
    let K := tail5RepairMiddle U
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ Q13.length=18 ∧
      (oddThirteenOut Q13).length=18 := by
  obtain ⟨w7,w8,w9,w10,w11,w12,w13⟩ := tail5repair_six_width18 U hU hlen
  have h13 := tail5repair_phase13_accepted U hU hzero
  have w14 := (accepted_width_eq 13 (by decide) _ _ h13).trans w13
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14⟩

#print axioms tailFour_r1_suffix
#print axioms tail5repair_phase13_accepted
#print axioms tail5repair_seven_original_edges
#print axioms tail5repair_seven_width18

end N76FlexibleCaps

import P196.Boundaries.Seam76.TerminalFourChain.TerminalFourSeventeenPorts

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false

theorem two_refined_original_entries (U : List Nat) (hU : ∀ x ∈ U,x≤18) :
    ∃ C, (∀ x ∈ C,x≤18) ∧ C.length=U.length+3 ∧
      mwedgeOK 10 (localEdge 5 (fourPredecessor 1 (resetCore (U++[0,10])))
        (fourSource 2 (mixed10 (resetCore (U++[0,10])))))=true ∧
      mwedgeOK 10 (localEdge 6 (fourSource 2 (mixed10 (resetCore (U++[0,10]))))
        (incomingTail 16 5 (compatibleElevenMiddle (C++[1,2]))))=true := by
  have hV : ∀ x ∈ U++[0],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl
    · exact hU x hx
    · decide
  have hc := norm_carry_le_one 10 (by decide) U 1 hU (by decide)
  have cd : (norm 10 U 1).2/10=0 := by omega
  have hlo : (norm 10 (U++[0]) 1).2=0 := by simp [norm_append,norm,cd]
  have hW : ∀ x ∈ U++[0,10],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    all_goals first | exact hU x hx | decide
  obtain ⟨C,hC,hform,hlen⟩ := attained_phase17_ports (U++[0]) hV hlo
  have hlen' : C.length=U.length+3 := by simpa [Nat.add_assoc] using hlen
  have hf : attainedWord (U++[0,10])=[11,17]++(C++[1,2,3,9]) := by
    simpa [List.append_assoc] using hform
  refine ⟨C,hC,hlen',phase5_reset_entry _ hW,?_⟩
  have h6 := phase6_terminal_four_entry 2 (mixed10 (resetCore (U++[0,10])))
    (by decide) (mixed10_summary _).2
  have hk : ((2+9)::innerWith 2 (mixed10 (resetCore (U++[0,10]))))++[10,4]=
      compatibleElevenMiddle (C++[1,2]) := by
    change (11::attainedWord (U++[0,10]))++[10,4]=_
    rw [hf]
    simp [compatibleElevenMiddle,List.append_assoc]
  simpa only [hk] using h6

theorem thirteen_original_edges (U : List Nat) (hU : ∀ x ∈ U,x≤18) :
    ∃ C, (∀ x ∈ C,x≤18) ∧ C.length=U.length+3 ∧
    let K := compatibleElevenMiddle (C++[1,2])
    let Q5 := fourPredecessor 1 (resetCore (U++[0,10]))
    let Q6 := fourSource 2 (mixed10 (resetCore (U++[0,10])))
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
    mwedgeOK 10 (localEdge 5 Q5 Q6)=true ∧
      mwedgeOK 10 (localEdge 6 Q6 Q7)=true ∧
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
  obtain ⟨C,hC,hlen,h5,h6⟩ := two_refined_original_entries U hU
  exact ⟨C,hC,hlen,h5,h6,compatible11_eleven_original_edges C hC⟩

theorem fourteen_width18_words (U : List Nat) (hU : ∀ x ∈ U,x≤18)
    (hUlen : U.length=3) :
    ∃ C, (∀ x ∈ C,x≤18) ∧ C.length=6 ∧
    let K := compatibleElevenMiddle (C++[1,2])
    let Q5 := fourPredecessor 1 (resetCore (U++[0,10]))
    let Q6 := fourSource 2 (mixed10 (resetCore (U++[0,10])))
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
    Q5.length=18 ∧ Q6.length=18 ∧ Q7.length=18 ∧ Q8.length=18 ∧
      Q9.length=18 ∧ Q10.length=18 ∧ Q11.length=18 ∧ Q12.length=18 ∧
      Q13.length=18 ∧ Q14.length=18 ∧ Q15.length=18 ∧ Q16.length=18 ∧
      Q17.length=18 ∧ (nextSeam 17 Q17).length=18 := by
  obtain ⟨C,hC,hlen,h5,h6⟩ := two_refined_original_entries U hU
  have hCl : C.length=6 := by omega
  have w5 : (fourPredecessor 1 (resetCore (U++[0,10]))).length=18 := by
    simp [fourPredecessor,resetCore,hUlen]
  have w6 := (accepted_width_eq 5 (by decide) _ _ h5).trans w5
  exact ⟨C,hC,hCl,w5,w6,compatible11_eleven_width18 C hC hCl⟩

#print axioms two_refined_original_entries
#print axioms thirteen_original_edges
#print axioms fourteen_width18_words
end N76FlexibleCaps.TerminalFourRepair

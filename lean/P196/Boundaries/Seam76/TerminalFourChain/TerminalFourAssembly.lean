import P196.Boundaries.Seam76.TerminalFourChain.TerminalFourPorts
import P196.Boundaries.Seam76.ForwardSeventeen.CompatibleElevenAssembly

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false

/-- The reset word supplies the same full leading11 word used by the
independently established original7..16 family. -/
theorem two_original_entries (W : List Nat) (hW : ∀ x ∈ W,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ B.length=W.length+3 ∧
      mwedgeOK 10 (localEdge 5 (fourPredecessor 1 (resetCore W))
        (fourSource 2 (mixed10 (resetCore W))))=true ∧
      mwedgeOK 10 (localEdge 6 (fourSource 2 (mixed10 (resetCore W)))
        (incomingTail 16 5 (compatibleElevenMiddle B)))=true := by
  obtain ⟨B,hB,hform,hlen⟩ := attained_ports W hW
  refine ⟨B,hB,hlen,phase5_reset_entry W hW,?_⟩
  have h6 := phase6_terminal_four_entry 2 (mixed10 (resetCore W))
    (by decide) (mixed10_summary _).2
  have hf : ((2+9) :: innerWith 2 (mixed10 (resetCore W))) ++ [10,4]=
      compatibleElevenMiddle B := by
    change (11 :: attainedWord W) ++ [10,4]=_
    rw [hform]
    simp [compatibleElevenMiddle,List.append_assoc]
  simpa only [hf] using h6

theorem twelve_original_edges (W : List Nat) (hW : ∀ x ∈ W,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ B.length=W.length+3 ∧
    let K := compatibleElevenMiddle B
    let Q5 := fourPredecessor 1 (resetCore W)
    let Q6 := fourSource 2 (mixed10 (resetCore W))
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
      mwedgeOK 10 (localEdge 16 Q16 (nextSeam 16 Q16))=true := by
  obtain ⟨B,hB,hlen,h5,h6⟩ := two_original_entries W hW
  exact ⟨B,hB,hlen,h5,h6,compatible11_ten_original_edges B hB⟩

theorem thirteen_width18_words (W : List Nat) (hW : ∀ x ∈ W,x≤18)
    (hWlen : W.length=5) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ B.length=8 ∧
    let K := compatibleElevenMiddle B
    let Q5 := fourPredecessor 1 (resetCore W)
    let Q6 := fourSource 2 (mixed10 (resetCore W))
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
    Q5.length=18 ∧ Q6.length=18 ∧ Q7.length=18 ∧ Q8.length=18 ∧
      Q9.length=18 ∧ Q10.length=18 ∧ Q11.length=18 ∧ Q12.length=18 ∧
      Q13.length=18 ∧ Q14.length=18 ∧ Q15.length=18 ∧ Q16.length=18 ∧
      (nextSeam 16 Q16).length=18 := by
  obtain ⟨B,hB,hlen,h5,h6⟩ := two_original_entries W hW
  have hBl : B.length=8 := by omega
  have w5 : (fourPredecessor 1 (resetCore W)).length=18 := by
    simp [fourPredecessor,resetCore,hWlen]
  have w6 := (accepted_width_eq 5 (by decide) _ _ h5).trans w5
  exact ⟨B,hB,hBl,w5,w6,compatible11_ten_width18 B hB hBl⟩

#print axioms two_original_entries
#print axioms twelve_original_edges
#print axioms thirteen_width18_words
end N76FlexibleCaps.TerminalFourRepair

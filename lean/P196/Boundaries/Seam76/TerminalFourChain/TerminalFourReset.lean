import P196.Boundaries.Seam76.TerminalFourChain.TerminalFourSupply

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false

def resetCore (W : List Nat) : List Nat := [9,3,10] ++ (W ++ [0,0,11])

/-- Both actual normalization exits and the complete mixed word are derived
from the displayed reset word, with no independent carry variables. -/
theorem reset_core_summary (W : List Nat) (hW : ∀ x ∈ W,x≤18) :
    (∀ x ∈ resetCore W,x≤18) ∧ (norm 10 (resetCore W) 1).2=1 ∧
    (norm 10 (resetCore W).reverse 0).2=0 ∧
    mixed10 (resetCore W)=[9,8,(norm 10 W.reverse 0).2] ++
      (mixed10 W ++ [(norm 10 W 1).2,1,2]) := by
  let c := (norm 10 W 1).2
  let e := (norm 10 W.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) W 1 hW (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) W.reverse 0
    (fun x hx => hW x (List.mem_reverse.mp hx)) (by decide)
  have cd : c/10=0 := by omega
  have cm : c%10=c := by omega
  have ed : (10+e)/10=1 := by omega
  have em : (10+e)%10=e := by omega
  have hlow : norm 10 (resetCore W) 1=
      ([0,4,0] ++ ((norm 10 W 1).1 ++ [c,0,1]),1) := by
    simp [resetCore,norm_append,norm,c,cd,cm]
  have hhigh : norm 10 (resetCore W).reverse 0=
      ([1,1,0] ++ ((norm 10 W.reverse 0).1 ++ [e,4,9]),0) := by
    simp [resetCore,List.reverse_append,norm_append,norm,e,ed,em,List.append_assoc]
  refine ⟨?_,by rw [hlow],by rw [hhigh],?_⟩
  · intro x hx
    simp only [resetCore,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl
    all_goals first | exact hW x hx | decide
  · unfold mixed10
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [c,0,1]) (l₂' := [0,1,1])
      (show (norm 10 W 1).1.length=(norm 10 W.reverse 0).1.reverse.length by simp [norm_length])
    simpa [List.reverse_append,List.append_assoc,c,e] using hz

theorem phase5_reset_entry (W : List Nat) (hW : ∀ x ∈ W,x≤18) :
    mwedgeOK 10 (localEdge 5 (fourPredecessor 1 (resetCore W))
      (fourSource 2 (mixed10 (resetCore W))))=true := by
  obtain ⟨hR,hl,hh,_⟩ := reset_core_summary W hW
  simpa only [hh] using phase5_terminal_four_supply 1 (resetCore W) (by decide) hR hl

#print axioms reset_core_summary
#print axioms phase5_reset_entry
end N76FlexibleCaps.TerminalFourRepair

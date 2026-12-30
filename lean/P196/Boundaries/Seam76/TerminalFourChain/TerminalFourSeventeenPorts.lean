import P196.Boundaries.Seam76.TerminalFourChain.TerminalFourAssembly
import P196.Boundaries.Seam76.ForwardSeventeen.CompatibleElevenSeventeen

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false

theorem inner_zero_one_one_two_tail (D : List Nat) (hD : ∀ x ∈ D,x≤18) :
    ∃ C, (∀ x ∈ C,x≤18) ∧ innerWith 2 (D++[0,1,1,2])=C++[1,2,3,9] := by
  let c := (norm 10 D 0).2
  let e := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have cd : c/10=0 := by omega
  have cm : c%10=c := by omega
  have hlow : norm 10 (D++[0,1,1,2]) 0=((norm 10 D 0).1++[c,1,1,2],0) := by
    simp [norm_append,norm,c,cd,cm]
  have hhigh : norm 10 (D++[0,1,1,2]).reverse 0=
      ([2,1,1,0]++(norm 10 D.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let C := List.zipWith (·+·) ((norm 10 D 0).1++[c])
    ((2+e)::(norm 10 D.reverse 0).1.reverse)
  have hform : innerWith 2 (D++[0,1,1,2])=C++[1,2,3,9] := by
    unfold innerWith
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [1,1,2,7]) (l₂' := [0,1,1,2])
      (show ((norm 10 D 0).1++[c]).length=
        ((2+e)::(norm 10 D.reverse 0).1.reverse).length by simp [norm_length])
    simpa [C,List.append_assoc] using hz
  have hT : ∀ x ∈ D++[0,1,1,2],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl
    all_goals first | exact hD x hx | decide
  refine ⟨C,?_,hform⟩
  intro x hx
  apply (inner_with_summary 2 _ (by decide) hT).2 x
  rw [hform]
  exact List.mem_append_left _ hx

/-- A last coefficient10 with its actual incoming carry0 creates the extra
attained1,2 suffix required by the existing phase17 extension. -/
theorem attained_phase17_ports (V : List Nat) (hV : ∀ x ∈ V,x≤18)
    (hlo : (norm 10 V 1).2=0) :
    ∃ C, (∀ x ∈ C,x≤18) ∧ attainedWord (V++[10])=[11,17]++(C++[1,2,3,9]) ∧
      C.length=V.length+2 := by
  let W := V++[10]
  have hW : ∀ x ∈ W,x≤18 := by
    intro x hx
    simp only [W,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl
    · exact hV x hx
    · decide
  have hlow : norm 10 W 1=((norm 10 V 1).1++[0],1) := by
    simp [W,norm_append,norm,hlo]
  have hhigh : norm 10 W.reverse 0=(0::(norm 10 V.reverse 1).1,(norm 10 V.reverse 1).2) := by
    simp [W,List.reverse_append,norm_append,norm]
  have hmixed : mixed10 W=mixedOne V++[0] := by
    unfold mixed10
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [0]) (l₂' := [0])
      (show (norm 10 V 1).1.length=(norm 10 V.reverse 1).1.reverse.length by simp [norm_length])
    simpa [mixedOne,List.reverse_cons] using hz
  let e := (norm 10 W.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) W.reverse 0
    (fun x hx => hW x (List.mem_reverse.mp hx)) (by decide)
  let D := [9,8,e]++mixedOne V
  have hD : ∀ x ∈ D,x≤18 := by
    intro x hx
    simp only [D,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    all_goals first | exact (mixed_one_summary V).2 x hx | omega
  have hT : mixed10 (resetCore W)=D++[0,1,1,2] := by
    have h := (reset_core_summary W hW).2.2.2
    rw [hmixed,hlow] at h
    simpa [D,e,List.append_assoc] using h
  obtain ⟨C0,hC0,hform0⟩ := inner_zero_one_one_two_tail D hD
  have hUt : attainedWord W=C0++[1,2,3,9] := by rw [attainedWord,hT,hform0]
  obtain ⟨B,hB,hUp,_⟩ := attained_ports W hW
  have hUlen : (attainedWord W).length=V.length+8 := by
    rw [attainedWord,(inner_with_summary 2 _ (by decide) (mixed10_summary _).2).1,
      (mixed10_summary _).1]
    simp [resetCore,W,Nat.add_assoc]
  have hClen : 2≤C0.length := by
    rw [hUt] at hUlen
    simp only [List.length_append,List.length_cons,List.length_nil] at hUlen
    omega
  cases C0 with
  | nil => simp at hClen
  | cons a C1 =>
    cases C1 with
    | nil => simp at hClen
    | cons b C =>
      have hab : a=11 ∧ b=17 ∧ C++[1,2,3,9]=B++[3,9] := by
        simpa only [List.cons_append,List.nil_append,List.cons.injEq] using hUt.symm.trans hUp
      rcases hab with ⟨rfl,rfl,_⟩
      refine ⟨C,?_,by simpa [W] using hUt,?_⟩
      · intro x hx
        exact hC0 x (by simp [hx])
      · rw [hUt] at hUlen
        simp only [List.length_append,List.length_cons,List.length_nil] at hUlen
        omega

#print axioms inner_zero_one_one_two_tail
#print axioms attained_phase17_ports
end N76FlexibleCaps.TerminalFourRepair

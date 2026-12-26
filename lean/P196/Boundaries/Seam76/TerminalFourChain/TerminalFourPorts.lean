import P196.Boundaries.Seam76.TerminalFourChain.TerminalFourReset
import P196.Boundaries.Seam76.PhaseFourEntry.FlexiblePorts

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false

theorem inner_nine_eight_prefix (e : Nat) (V : List Nat) (he : e≤1)
    (hV : ∀ x ∈ V,x≤18) :
    ∃ B, innerWith 2 ([9,8,e] ++ V)=[11,17] ++ B := by
  let t := (norm 10 V.reverse 0).2
  let c := (norm 10 V 0).2
  have ht : t≤1 := norm_carry_le_one 10 (by decide) V.reverse 0
    (fun x hx => hV x (List.mem_reverse.mp hx)) (by decide)
  have ed : e/10=0 := by omega
  have em : e%10=e := by omega
  have etd : (e+t)/10=0 := by omega
  have etm : (e+t)%10=e+t := by omega
  have hlow : norm 10 ([9,8,e] ++ V) 0=
      ([9,8,e] ++ (norm 10 V 0).1,c) := by
    simp [norm_append,norm,c,ed,em]
  have hhigh : norm 10 ([9,8,e] ++ V).reverse 0=
      ((norm 10 V.reverse 0).1 ++ [e+t,8,9],0) := by
    simp [List.reverse_append,norm_append,norm,t,etd,etm]
  let B := List.zipWith (·+·) (e :: ((norm 10 V 0).1 ++ [7+c]))
    (8 :: (e+t) :: (norm 10 V.reverse 0).1.reverse)
  refine ⟨B,?_⟩
  unfold innerWith
  rw [hlow,hhigh]
  simp [List.reverse_append,List.append_assoc,B]

def attainedWord (W : List Nat) : List Nat := innerWith 2 (mixed10 (resetCore W))

/-- One and the same attained middle has both the required left prefix and
the required right suffix. The existential list is shared, not spliced. -/
theorem attained_ports (W : List Nat) (hW : ∀ x ∈ W,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ attainedWord W=[11,17] ++ (B ++ [3,9]) ∧
      B.length=W.length+3 := by
  obtain ⟨hR,hlo,hhi,hform⟩ := reset_core_summary W hW
  let c := (norm 10 W 1).2
  let e := (norm 10 W.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) W 1 hW (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) W.reverse 0
    (fun x hx => hW x (List.mem_reverse.mp hx)) (by decide)
  let D := [9,8,e] ++ (mixed10 W ++ [c])
  let V := mixed10 W ++ [c,1,2]
  have hD : ∀ x ∈ D,x≤18 := by
    intro x hx
    simp only [D,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl
    all_goals first | exact (mixed10_summary W).2 x hx | omega
  have hV : ∀ x ∈ V,x≤18 := by
    intro x hx
    simp only [V,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    all_goals first | exact (mixed10_summary W).2 x hx | omega
  have htail : mixed10 (resetCore W)=D ++ [1,2] := by
    simpa [D,c,e,List.append_assoc] using hform
  have hprefix : mixed10 (resetCore W)=[9,8,e] ++ V := by
    simpa [V,c,e] using hform
  obtain ⟨B0,hB0,hUtail⟩ := inner_with_one_two_tail 2 D (by decide) hD
  have hUt : attainedWord W=B0 ++ [3,9] := by rw [attainedWord,htail,hUtail]
  obtain ⟨V0,hUprefix⟩ := inner_nine_eight_prefix e V he hV
  have hUp : attainedWord W=[11,17] ++ V0 := by rw [attainedWord,hprefix,hUprefix]
  have hUlen : (attainedWord W).length=W.length+7 := by
    rw [attainedWord,(inner_with_summary 2 _ (by decide) (mixed10_summary _).2).1,
      (mixed10_summary _).1]
    simp [resetCore,Nat.add_assoc]
  have hBlen : 2≤B0.length := by
    rw [hUt] at hUlen
    simp only [List.length_append,List.length_cons,List.length_nil] at hUlen
    omega
  cases B0 with
  | nil => simp at hBlen
  | cons a B1 =>
    cases B1 with
    | nil => simp at hBlen
    | cons b B =>
      have hab : a=11 ∧ b=17 ∧ B ++ [3,9]=V0 := by
        simpa only [List.cons_append,List.nil_append,List.cons.injEq] using hUt.symm.trans hUp
      rcases hab with ⟨rfl,rfl,_⟩
      refine ⟨B,?_,by simpa using hUt,?_⟩
      · intro x hx
        exact hB0 x (by simp [hx])
      · rw [hUt] at hUlen
        simp only [List.length_append,List.length_cons,List.length_nil] at hUlen
        omega

#print axioms inner_nine_eight_prefix
#print axioms attained_ports
end N76FlexibleCaps.TerminalFourRepair

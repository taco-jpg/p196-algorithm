import P196.DigitCarry.RunDynamics.RunRewrite.Local

/-! Complete shifted folding, including both endpoints and every bond. -/

namespace PaperRunRewrite

open Agent109

theorem head_tail (D : Word) (h : D≠[]) : D.headD 0::D.tail=D := by
  cases D with
  | nil => exact False.elim (h rfl)
  | cons d ds => rfl

theorem init_last (D : Word) (h : D≠[]) : D.dropLast++[D.getLastD 0]=D := by
  induction D with
  | nil => exact False.elim (h rfl)
  | cons d ds ih =>
      cases ds with
      | nil => rfl
      | cons e es => simpa using congrArg (List.cons d) (ih (by simp))

theorem last_reverse (D : Word) : D.reverse.getLastD 0=D.headD 0 := by
  simp only [List.getLastD_eq_getLast?,List.getLast?_reverse,List.headD_eq_head?_getD]

theorem overlap_append (A B C D : Word) (hAC : A.length=C.length)
    (ha : A≠[]) (hb : B≠[]) (hc : C≠[]) (hd : D≠[]) :
    overlap (A++B) (C++D)=
      overlap A C ++ [B.headD 0+C.getLastD 0] ++ overlap B D := by
  unfold overlap
  rw [List.tail_append_of_ne_nil ha,List.dropLast_append_of_ne_nil hd]
  conv => lhs; rw [← init_last C hc,← head_tail B hb]
  rw [List.append_assoc,zipAdd_append _ _ _ _ (by simp [hAC])]
  simp only [List.singleton_append,zipAdd,List.append_assoc]

theorem pair_append_one (D : Word) (h : D≠[]) :
    pair (D++[1])=[D.headD 0+1] ++ overlap D D.reverse ++ [D.headD 0+1] := by
  have hz := zipAdd_append D.tail [1] D.reverse.dropLast [D.headD 0]
    (by simp)
  have hi : D.reverse.dropLast++[D.headD 0]=D.reverse := by
    rw [← last_reverse]
    exact init_last _ (by simpa using h)
  rw [hi] at hz
  unfold pair
  rw [List.reverse_append]
  conv => lhs; arg 1; rw [← head_tail D h]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,zipAdd]
  rw [hz]
  simp only [zipAdd,List.append_nil,overlap,List.singleton_append,Nat.add_comm 1]

theorem overlap_length (D E : Word) (h : D.length=E.length) :
    (overlap D E).length=D.length-1 := by
  rw [overlap,zipAdd_length _ _ (by simp [h])]
  simp

end PaperRunRewrite

#print axioms PaperRunRewrite.overlap_append
#print axioms PaperRunRewrite.pair_append_one

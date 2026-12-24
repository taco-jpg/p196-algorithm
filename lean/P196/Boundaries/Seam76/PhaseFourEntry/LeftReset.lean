import P196.Boundaries.Seam76.PhaseFourEntry.LeftSupply

namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

def leftResetCore (V : List Nat) : List Nat := 10 :: (V ++ [7,10,10])

/-- A fixed reset supplies both actual high-carry predecessor ports and the
last two coefficients needed by the later terminal-five construction. -/
theorem left_reset_summary (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (∀ x ∈ leftResetCore V,x≤18) ∧ (norm 10 (leftResetCore V) 1).2=1 ∧
    (norm 10 (leftResetCore V).reverse 1).2=1 ∧
    (mixedOne (leftResetCore V)).length=V.length+4 ∧
    ∃ D, (∀ x ∈ D,x≤18) ∧ mixedOne (leftResetCore V)=D ++ [1,2] := by
  let c := (norm 10 V 1).2
  let e := (norm 10 V.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) V 1 hV (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) V.reverse 0
    (fun x hx => hV x (List.mem_reverse.mp hx)) (by decide)
  have hcdiv : (7+c)/10=0 := by omega
  have hcmod : (7+c)%10=7+c := by omega
  have hediv : (10+e)/10=1 := by omega
  have hemod : (10+e)%10=e := by omega
  have hlow : norm 10 (leftResetCore V) 1=
      (1 :: ((norm 10 V 1).1 ++ [7+c,0,1]),1) := by
    simp [leftResetCore,norm_append,norm,c,hcdiv,hcmod]
  have hhigh : norm 10 (leftResetCore V).reverse 1=
      ([1,1,8] ++ ((norm 10 V.reverse 0).1 ++ [e]),1) := by
    simp [leftResetCore,List.reverse_cons,List.reverse_append,norm_append,norm,e,hediv,hemod]
  let D := (1+e) :: (List.zipWith (·+·) (norm 10 V 1).1
    (norm 10 V.reverse 0).1.reverse ++ [15+c])
  have hform : mixedOne (leftResetCore V)=D ++ [1,2] := by
    unfold mixedOne
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [7+c,0,1]) (l₂' := [8,1,1])
      (show (norm 10 V 1).1.length=(norm 10 V.reverse 0).1.reverse.length by simp [norm_length])
    have hs : 7+c+8=15+c := by omega
    simpa [D,List.reverse_append,List.append_assoc,hs] using hz
  refine ⟨?_,by rw [hlow],by rw [hhigh],?_,D,?_,hform⟩
  · intro x hx
    simp only [leftResetCore,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl | rfl
    all_goals first | exact hV x hx | decide
  · rw [(mixed_one_summary _).1]
    simp [leftResetCore,Nat.add_assoc]
  · intro x hx
    apply (mixed_one_summary (leftResetCore V)).2 x
    rw [hform]
    exact List.mem_append_left _ hx

theorem phase5_left_reset_entry (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (leftPredecessor (leftResetCore V))
      (lowNineSource (mixedOne (leftResetCore V))))=true := by
  obtain ⟨hR,hl,hh,_⟩ := left_reset_summary V hV
  exact phase5_left_supply _ hR hl hh

#print axioms left_reset_summary
#print axioms phase5_left_reset_entry
end N76FlexibleCaps.PhaseFourEntry

import P196.Boundaries.Seam76.PhaseFourEntry.FlexibleLeftSupply

namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

def resetCoreWith (a : Nat) (V : List Nat) : List Nat := 10 :: (V ++ [a,10,10])

/-- The variable reset retains the actual exits and the final two mixed
coefficients of the earlier fixed reset calculation. -/
theorem reset_with_summary (a : Nat) (V : List Nat) (ha : a≤8)
    (hV : ∀ x ∈ V,x≤18) :
    (∀ x ∈ resetCoreWith a V,x≤18) ∧ (norm 10 (resetCoreWith a V) 1).2=1 ∧
    (norm 10 (resetCoreWith a V).reverse 1).2=1 ∧
    (mixedOne (resetCoreWith a V)).length=V.length+4 ∧
    ∃ D, (∀ x ∈ D,x≤18) ∧ mixedOne (resetCoreWith a V)=D ++ [1,2] := by
  let c := (norm 10 V 1).2
  let e := (norm 10 V.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) V 1 hV (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) V.reverse 0
    (fun x hx => hV x (List.mem_reverse.mp hx)) (by decide)
  have hcdiv : (a+c)/10=0 := by omega
  have hcmod : (a+c)%10=a+c := by omega
  have hadiv : (a+1)/10=0 := by omega
  have hamod : (a+1)%10=a+1 := by omega
  have hediv : (10+e)/10=1 := by omega
  have hemod : (10+e)%10=e := by omega
  have hlow : norm 10 (resetCoreWith a V) 1=
      (1 :: ((norm 10 V 1).1 ++ [a+c,0,1]),1) := by
    simp [resetCoreWith,norm_append,norm,c,hcdiv,hcmod]
  have hhigh : norm 10 (resetCoreWith a V).reverse 1=
      ([1,1,a+1] ++ ((norm 10 V.reverse 0).1 ++ [e]),1) := by
    simp [resetCoreWith,List.reverse_cons,List.reverse_append,norm_append,norm,e,
      hediv,hemod,hadiv,hamod]
  let D := (1+e) :: (List.zipWith (·+·) (norm 10 V 1).1
    (norm 10 V.reverse 0).1.reverse ++ [2*a+1+c])
  have hform : mixedOne (resetCoreWith a V)=D ++ [1,2] := by
    unfold mixedOne
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [a+c,0,1]) (l₂' := [a+1,1,1])
      (show (norm 10 V 1).1.length=(norm 10 V.reverse 0).1.reverse.length by simp [norm_length])
    have hs : a+c+(a+1)=2*a+1+c := by omega
    simpa [D,List.reverse_append,List.append_assoc,hs] using hz
  refine ⟨?_,by rw [hlow],by rw [hhigh],?_,D,?_,hform⟩
  · intro x hx
    simp only [resetCoreWith,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl | rfl
    all_goals first | exact hV x hx | omega
  · rw [(mixed_one_summary _).1]
    simp [resetCoreWith,Nat.add_assoc]
  · intro x hx
    apply (mixed_one_summary (resetCoreWith a V)).2 x
    rw [hform]
    exact List.mem_append_left _ hx

theorem phase5_with_reset_entry (q a : Nat) (V : List Nat) (hq : q≤3)
    (ha : a≤8) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (flexiblePredecessor q (resetCoreWith a V))
      (flexibleSource (2*q+1) (mixedOne (resetCoreWith a V))))=true := by
  obtain ⟨hR,hl,hh,_⟩ := reset_with_summary a V ha hV
  simpa only [hh] using phase5_flexible_supply q (resetCoreWith a V) hq hR hl

#print axioms reset_with_summary
#print axioms phase5_with_reset_entry
end N76FlexibleCaps.PhaseFourEntry

import P196.SeamPeriod76.TerminalFiveTenEdgeChain.HighSupply

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

def highResetCore (V : List Nat) : List Nat := 10 :: (V ++ [0,10,10])

/-- A fixed reset supplies both actual high-carry predecessor ports and the
last two coefficients needed by the later terminal-five construction. -/
theorem high_reset_summary (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (∀ x ∈ highResetCore V,x≤18) ∧ (norm 10 (highResetCore V) 0).2=1 ∧
    (norm 10 (highResetCore V).reverse 1).2=1 ∧
    (mixed (highResetCore V)).length=V.length+4 ∧
    ∃ D, (∀ x ∈ D,x≤18) ∧ mixed (highResetCore V)=D ++ [1,2] := by
  let c := (norm 10 V 1).2
  let e := (norm 10 V.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) V 1 hV (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) V.reverse 0
    (fun x hx => hV x (List.mem_reverse.mp hx)) (by decide)
  have hcdiv : c/10=0 := by omega
  have hcmod : c%10=c := by omega
  have hediv : (10+e)/10=1 := by omega
  have hemod : (10+e)%10=e := by omega
  have hlow : norm 10 (highResetCore V) 0=
      (0 :: ((norm 10 V 1).1 ++ [c,0,1]),1) := by
    simp [highResetCore,norm_append,norm,c,hcdiv,hcmod]
  have hhigh : norm 10 (highResetCore V).reverse 1=
      ([1,1,1] ++ ((norm 10 V.reverse 0).1 ++ [e]),1) := by
    simp [highResetCore,List.reverse_cons,List.reverse_append,norm_append,norm,e,hediv,hemod]
  let D := e :: (List.zipWith (·+·) (norm 10 V 1).1
    (norm 10 V.reverse 0).1.reverse ++ [c+1])
  have hform : mixed (highResetCore V)=D ++ [1,2] := by
    unfold mixed
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [c,0,1]) (l₂' := [1,1,1])
      (show (norm 10 V 1).1.length=(norm 10 V.reverse 0).1.reverse.length by simp [norm_length])
    simpa [D,List.reverse_append,List.append_assoc] using hz
  refine ⟨?_,by rw [hlow],by rw [hhigh],?_,D,?_,hform⟩
  · intro x hx
    simp only [highResetCore,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl | rfl
    all_goals first | exact hV x hx | decide
  · rw [(mixed_summary _).1]
    simp [highResetCore,Nat.add_assoc]
  · intro x hx
    apply (mixed_summary (highResetCore V)).2 x
    rw [hform]
    exact List.mem_append_left _ hx

theorem phase5_high_reset_entry (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (highPredecessor (highResetCore V))
      (highSource (mixed (highResetCore V))))=true := by
  obtain ⟨hR,hl,hh,_⟩ := high_reset_summary V hV
  exact phase5_high_supply _ hR hl hh

#print axioms high_reset_summary
#print axioms phase5_high_reset_entry
end N76FlexibleCaps.TerminalFiveEntry

import P196.Boundaries.Seam76.TerminalFiveEntry.TerminalFiveEntry

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.PhaseFiveEntry
set_option Elab.async false

def mixed (R : List Nat) : List Nat :=
  List.zipWith (·+·) (norm 10 R 0).1 (norm 10 R.reverse 1).1.reverse

def supply (R : List Nat) : List Nat := 0 :: (R ++ [13,11])

theorem mixed_summary (R : List Nat) :
    (mixed R).length=R.length ∧ (∀ x ∈ mixed R,x≤18) := by
  refine ⟨by simp [mixed,norm_length],?_⟩
  intro x hx
  change x ∈ List.zipWith (·+·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := norm_digit_lt 10 (by decide) R 0 a ha
  have hb' := norm_digit_lt 10 (by decide) R.reverse 1 b (List.mem_reverse.mp hb)
  change a+b=x at hx
  omega

theorem phase5_supply (R : List Nat) (hR : ∀ x ∈ R,x≤18)
    (hlo : (norm 10 R 0).2=0) (hhi : (norm 10 R.reverse 1).2=1) :
    mwedgeOK 10 (localEdge 5 (predecessor 0 (supply R)) (source (mixed R)))=true := by
  have hS : ∀ x ∈ supply R,x≤18 := by
    intro x hx
    simp only [supply,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl
    · decide
    · exact hR x hx
    · decide
    · decide
  have hlow : norm 10 (supply R) 0=(0 :: ((norm 10 R 0).1 ++ [3,2]),1) := by
    simp [supply,norm_append,norm,hlo]
  have hhigh : norm 10 (supply R).reverse 0=
      ([1,4] ++ ((norm 10 R.reverse 1).1 ++ [1]),0) := by
    simp [supply,List.reverse_cons,List.reverse_append,norm_append,norm,hhi]
  have hp : pairMiddle (supply R)=(1 :: mixed R) ++ [7,3] := by
    unfold pairMiddle
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [3,2]) (l₂' := [4,1])
      (show (norm 10 R 0).1.length=(norm 10 R.reverse 1).1.reverse.length by simp [norm_length])
    simpa [mixed,List.reverse_append,List.append_assoc] using hz
  have h := phase5_entry 0 (supply R) (by decide) hS
    (by rw [hlow]) (by rw [hhigh])
  rw [hp] at h
  simpa [source] using h

def resetCore (V : List Nat) : List Nat := 10 :: (V ++ [0,0])

/-- The double zero forces the mixed target to end1, while the leading10
forces the high carry needed by the actual phase5 predecessor. -/
theorem reset_summary (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (∀ x ∈ resetCore V,x≤18) ∧ (norm 10 (resetCore V) 0).2=0 ∧
    (norm 10 (resetCore V).reverse 1).2=1 ∧
    (mixed (resetCore V)).length=V.length+3 ∧
    ∃ D, (∀ x ∈ D,x≤18) ∧ mixed (resetCore V)=D ++ [1] := by
  let c := (norm 10 V 1).2
  let e := (norm 10 V.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) V 1 hV (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) V.reverse 0
    (fun x hx => hV x (List.mem_reverse.mp hx)) (by decide)
  have hcdiv : c/10=0 := by omega
  have hcmod : c%10=c := by omega
  have hediv : (10+e)/10=1 := by omega
  have hemod : (10+e)%10=e := by omega
  have hlow : norm 10 (resetCore V) 0=
      (0 :: ((norm 10 V 1).1 ++ [c,0]),0) := by
    simp [resetCore,norm_append,norm,c,hcdiv,hcmod]
  have hhigh : norm 10 (resetCore V).reverse 1=
      ([1,0] ++ ((norm 10 V.reverse 0).1 ++ [e]),1) := by
    simp [resetCore,List.reverse_cons,List.reverse_append,norm_append,norm,e,hediv,hemod]
  let D := e :: (List.zipWith (·+·) (norm 10 V 1).1
    (norm 10 V.reverse 0).1.reverse ++ [c])
  have hform : mixed (resetCore V)=D ++ [1] := by
    unfold mixed
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [c,0]) (l₂' := [0,1])
      (show (norm 10 V 1).1.length=(norm 10 V.reverse 0).1.reverse.length by simp [norm_length])
    simpa [D,List.reverse_append,List.append_assoc] using hz
  refine ⟨?_,by rw [hlow],by rw [hhigh],?_,D,?_,hform⟩
  · intro x hx
    simp only [resetCore,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl
    · decide
    · exact hV x hx
    · decide
    · decide
  · rw [(mixed_summary _).1]
    simp [resetCore,Nat.add_assoc]
  · intro x hx
    apply (mixed_summary (resetCore V)).2 x
    rw [hform]
    exact List.mem_append_left _ hx

theorem phase5_reset_entry (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (predecessor 0 (supply (resetCore V)))
      (source (mixed (resetCore V))))=true := by
  obtain ⟨hR,hl,hh,_⟩ := reset_summary V hV
  exact phase5_supply _ hR hl hh

#print axioms mixed_summary
#print axioms phase5_supply
#print axioms reset_summary
#print axioms phase5_reset_entry
end N76FlexibleCaps.TerminalFiveEntry

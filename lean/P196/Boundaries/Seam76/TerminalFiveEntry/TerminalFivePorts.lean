import P196.Boundaries.Seam76.TerminalFiveEntry.PhaseFiveSupply

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.PhaseFiveEntry
set_option Elab.async false

theorem inner_one_tail (D : List Nat) (hD : ∀ x ∈ D,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ inner (D ++ [1])=B ++ [8] := by
  let c := (norm 10 D 0).2
  let e := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have hd : (1+c)/10=0 := by omega
  have hm : (1+c)%10=1+c := by omega
  have hlow : norm 10 (D ++ [1]) 0=((norm 10 D 0).1 ++ [1+c],0) := by
    simp [norm_append,norm,c,hd,hm]
  have hhigh : norm 10 (D ++ [1]).reverse 0=
      (1 :: (norm 10 D.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let B := List.zipWith (·+·) ((norm 10 D 0).1 ++ [1+c])
    ((1+e) :: (norm 10 D.reverse 0).1.reverse)
  have hform : inner (D ++ [1])=B ++ [8] := by
    unfold inner
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [7]) (l₂' := [1])
      (show ((norm 10 D 0).1 ++ [1+c]).length=
        ((1+e) :: (norm 10 D.reverse 0).1.reverse).length by simp [norm_length])
    simpa [B,List.append_assoc] using hz
  have hT : ∀ x ∈ D ++ [1],x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · have := List.mem_singleton.mp hx
      omega
  refine ⟨B,?_,hform⟩
  intro x hx
  apply (inner_summary _ hT).2 x
  rw [hform]
  exact List.mem_append_left _ hx

def entryWord (V : List Nat) : List Nat := inner (mixed (resetCore V))

theorem entry_ports (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (entryWord V).length=V.length+4 ∧ (∀ x ∈ entryWord V,x≤18) ∧
    (norm 10 (10 :: entryWord V) 1).2=0 ∧
    ∃ B, (∀ x ∈ B,x≤18) ∧ entryWord V=B ++ [8] := by
  obtain ⟨hR,hlo,hhi,hTlen,D,hD,hT⟩ := reset_summary V hV
  obtain ⟨B,hB,hform⟩ := inner_one_tail D hD
  have hU : entryWord V=B ++ [8] := by rw [entryWord,hT,hform]
  have hbound := (inner_summary (mixed (resetCore V)) (mixed_summary _).2).2
  refine ⟨?_,hbound,?_,B,hB,hU⟩
  · have hlen := (inner_summary (mixed (resetCore V)) (mixed_summary _).2).1
    change (inner (mixed (resetCore V))).length=V.length+4
    omega
  · rw [hU]
    have hc := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
    have hd : (8+(norm 10 B 1).2)/10=0 := by omega
    simp [norm,norm_append,hd]

theorem two_original_entries (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (predecessor 0 (supply (resetCore V)))
      (source (mixed (resetCore V))))=true ∧
    mwedgeOK 10 (localEdge 6 (source (mixed (resetCore V)))
      (incomingTail 16 5 ((10 :: entryWord V) ++ [10,4])))=true :=
  ⟨phase5_reset_entry V hV,phase6_entry _ (mixed_summary _).2⟩

theorem entry_width18 (V : List Nat) (hV : ∀ x ∈ V,x≤18) (hlen : V.length=8) :
    (predecessor 0 (supply (resetCore V))).length=18 ∧
    (source (mixed (resetCore V))).length=18 ∧
    (incomingTail 16 5 ((10 :: entryWord V) ++ [10,4])).length=18 := by
  have h0 : (predecessor 0 (supply (resetCore V))).length=18 := by
    simp [predecessor,supply,resetCore,hlen]
  obtain ⟨h5,h6⟩ := two_original_entries V hV
  have h1 := (accepted_width_eq 5 (by decide) _ _ h5).trans h0
  have h2 := (accepted_width_eq 6 (by decide) _ _ h6).trans h1
  exact ⟨h0,h1,h2⟩

#print axioms inner_one_tail
#print axioms entry_ports
#print axioms two_original_entries
#print axioms entry_width18
end N76FlexibleCaps.TerminalFiveEntry

import P196.SeamPeriod76.TerminalFiveTenEdgeChain.HighReset

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

theorem inner_one_two_tail (D : List Nat) (hD : ∀ x ∈ D,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ inner (D ++ [1,2])=B ++ [3,9] := by
  let c := (norm 10 D 0).2
  let e := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have hd : (1+c)/10=0 := by omega
  have hm : (1+c)%10=1+c := by omega
  have hlow : norm 10 (D ++ [1,2]) 0=((norm 10 D 0).1 ++ [1+c,2],0) := by
    simp [norm_append,norm,c,hd,hm]
  have hhigh : norm 10 (D ++ [1,2]).reverse 0=
      ([2,1] ++ (norm 10 D.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let B := List.zipWith (·+·) ((norm 10 D 0).1 ++ [1+c])
    ((1+e) :: (norm 10 D.reverse 0).1.reverse)
  have hform : inner (D ++ [1,2])=B ++ [3,9] := by
    unfold inner
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [2,7]) (l₂' := [1,2])
      (show ((norm 10 D 0).1 ++ [1+c]).length=
        ((1+e) :: (norm 10 D.reverse 0).1.reverse).length by simp [norm_length])
    simpa [B,List.append_assoc] using hz
  have hT : ∀ x ∈ D ++ [1,2],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    all_goals first | exact hD x hx | decide
  refine ⟨B,?_,hform⟩
  intro x hx
  apply (inner_summary _ hT).2 x
  rw [hform]
  exact List.mem_append_left _ hx

def highEntryWord (V : List Nat) : List Nat := inner (mixed (highResetCore V))

theorem high_entry_ports (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (highEntryWord V).length=V.length+5 ∧ (∀ x ∈ highEntryWord V,x≤18) ∧
    (norm 10 (10 :: highEntryWord V) 1).2=0 ∧
    ∃ B, (∀ x ∈ B,x≤18) ∧ highEntryWord V=B ++ [3,9] := by
  obtain ⟨hR,hlo,hhi,hTlen,D,hD,hT⟩ := high_reset_summary V hV
  obtain ⟨B,hB,hform⟩ := inner_one_two_tail D hD
  have hU : highEntryWord V=B ++ [3,9] := by rw [highEntryWord,hT,hform]
  have hbound := (inner_summary (mixed (highResetCore V)) (mixed_summary _).2).2
  refine ⟨?_,hbound,?_,B,hB,hU⟩
  · have hlen := (inner_summary (mixed (highResetCore V)) (mixed_summary _).2).1
    change (inner (mixed (highResetCore V))).length=V.length+5
    omega
  · rw [hU]
    have hc := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
    have hd : (3+(norm 10 B 1).2)/10=0 := by omega
    simp [norm,norm_append,hd]

theorem two_high_original_entries (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (highPredecessor (highResetCore V))
      (highSource (mixed (highResetCore V))))=true ∧
    mwedgeOK 10 (localEdge 6 (highSource (mixed (highResetCore V)))
      (incomingTail 16 5 ((10 :: highEntryWord V) ++ [10,4])))=true :=
  ⟨phase5_high_reset_entry V hV,phase6_high_entry _ (mixed_summary _).2⟩

theorem high_entry_width18 (V : List Nat) (hV : ∀ x ∈ V,x≤18) (hlen : V.length=7) :
    (highPredecessor (highResetCore V)).length=18 ∧
    (highSource (mixed (highResetCore V))).length=18 ∧
    (incomingTail 16 5 ((10 :: highEntryWord V) ++ [10,4])).length=18 := by
  have h0 : (highPredecessor (highResetCore V)).length=18 := by
    simp [highPredecessor,highResetCore,hlen]
  obtain ⟨h5,h6⟩ := two_high_original_entries V hV
  have h1 := (accepted_width_eq 5 (by decide) _ _ h5).trans h0
  have h2 := (accepted_width_eq 6 (by decide) _ _ h6).trans h1
  exact ⟨h0,h1,h2⟩

#print axioms inner_one_two_tail
#print axioms high_entry_ports
#print axioms two_high_original_entries
#print axioms high_entry_width18
end N76FlexibleCaps.TerminalFiveEntry

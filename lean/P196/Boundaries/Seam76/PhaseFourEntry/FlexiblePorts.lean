import P196.Boundaries.Seam76.PhaseFourEntry.FlexibleReset

namespace N76FlexibleCaps.PhaseFourEntry
open N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

theorem inner_with_one_two_tail (r : Nat) (D : List Nat) (hr : r≤8) (hD : ∀ x ∈ D,x≤18) :
    ∃ B, (∀ x ∈ B,x≤18) ∧ innerWith r (D ++ [1,2])=B ++ [3,9] := by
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
    ((r+e) :: (norm 10 D.reverse 0).1.reverse)
  have hform : innerWith r (D ++ [1,2])=B ++ [3,9] := by
    unfold innerWith
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [2,7]) (l₂' := [1,2])
      (show ((norm 10 D 0).1 ++ [1+c]).length=
        ((r+e) :: (norm 10 D.reverse 0).1.reverse).length by simp [norm_length])
    simpa [B,List.append_assoc] using hz
  have hT : ∀ x ∈ D ++ [1,2],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    all_goals first | exact hD x hx | decide
  refine ⟨B,?_,hform⟩
  intro x hx
  apply (inner_with_summary r _ hr hT).2 x
  rw [hform]
  exact List.mem_append_left _ hx

def attainedWord (q a : Nat) (V : List Nat) : List Nat := innerWith (2*q+1) (mixedOne (resetCoreWith a V))

theorem attained_word_ports (q a : Nat) (V : List Nat) (hq : q≤3) (ha : a≤8) (hV : ∀ x ∈ V,x≤18) :
    (attainedWord q a V).length=V.length+5 ∧ (∀ x ∈ attainedWord q a V,x≤18) ∧
    (norm 10 ((10+2*q) :: attainedWord q a V) 1).2=0 ∧
    ∃ B, (∀ x ∈ B,x≤18) ∧ attainedWord q a V=B ++ [3,9] := by
  obtain ⟨hR,hlo,hhi,hTlen,D,hD,hT⟩ := reset_with_summary a V ha hV
  obtain ⟨B,hB,hform⟩ := inner_with_one_two_tail (2*q+1) D (by omega) hD
  have hU : attainedWord q a V=B ++ [3,9] := by rw [attainedWord,hT,hform]
  have hbound := (inner_with_summary (2*q+1) (mixedOne (resetCoreWith a V)) (by omega) (mixed_one_summary _).2).2
  refine ⟨?_,hbound,?_,B,hB,hU⟩
  · have hlen := (inner_with_summary (2*q+1) (mixedOne (resetCoreWith a V)) (by omega) (mixed_one_summary _).2).1
    change (innerWith (2*q+1) (mixedOne (resetCoreWith a V))).length=V.length+5
    omega
  · rw [hU]
    have hc := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
    have hd : (3+(norm 10 B 1).2)/10=0 := by omega
    have hlead : (10+2*q+1)/10=1 := by omega
    simp [norm,norm_append,hd,hlead]

theorem two_flexible_original_entries (q a : Nat) (V : List Nat) (hq : q≤3) (ha : a≤8) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (flexiblePredecessor q (resetCoreWith a V))
      (flexibleSource (2*q+1) (mixedOne (resetCoreWith a V))))=true ∧
    mwedgeOK 10 (localEdge 6 (flexibleSource (2*q+1) (mixedOne (resetCoreWith a V)))
      (incomingTail 16 5 (((10+2*q) :: attainedWord q a V) ++ [10,4])))=true := by
  refine ⟨phase5_with_reset_entry q a V hq ha hV,?_⟩
  have h := phase6_flexible_left_entry (2*q+1) (mixedOne (resetCoreWith a V)) (by omega) (mixed_one_summary _).2
  simpa only [show 2*q+1+9=10+2*q by omega,attainedWord] using h

theorem flexible_entry_width18 (q a : Nat) (V : List Nat) (hq : q≤3) (ha : a≤8) (hV : ∀ x ∈ V,x≤18) (hlen : V.length=7) :
    (flexiblePredecessor q (resetCoreWith a V)).length=18 ∧
    (flexibleSource (2*q+1) (mixedOne (resetCoreWith a V))).length=18 ∧
    (incomingTail 16 5 (((10+2*q) :: attainedWord q a V) ++ [10,4])).length=18 := by
  have h0 : (flexiblePredecessor q (resetCoreWith a V)).length=18 := by
    simp [flexiblePredecessor,resetCoreWith,hlen]
  obtain ⟨h5,h6⟩ := two_flexible_original_entries q a V hq ha hV
  have h1 := (accepted_width_eq 5 (by decide) _ _ h5).trans h0
  have h2 := (accepted_width_eq 6 (by decide) _ _ h6).trans h1
  exact ⟨h0,h1,h2⟩

#print axioms inner_with_one_two_tail
#print axioms attained_word_ports
#print axioms two_flexible_original_entries
#print axioms flexible_entry_width18
end N76FlexibleCaps.PhaseFourEntry

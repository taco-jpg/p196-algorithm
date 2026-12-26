import P196.Boundaries.Seam76.TerminalFiveEntry.PhaseFiveSupply

/-! An actual original phase3 predecessor for the revised phase4 entry.
This terminal10 variant follows the earlier phase3 complete-window proof.
The published mixed normalization word is imported unchanged. -/
namespace N76FlexibleCaps.PhaseThreeLastTen

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.PhaseFiveEntry N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

def source (R : List Nat) : List Nat :=
  [10,10,14,0] ++ (R ++ [14,13,1,3,17,14,2,5])

def target (P : List Nat) : List Nat :=
  [2,2,9,1] ++ (P ++ [10,7,3,7,15,9,5,10])

/-- Both hypotheses are actual exits of the same complete middle. -/
theorem phase3_last10_entry (R : List Nat) (hR : ∀ x ∈ R, x ≤ 18)
    (hlo : (norm 10 R 0).2=1) (hhi : (norm 10 R.reverse 1).2=0) :
    mwedgeOK 10 (localEdge 3 (source R) (target (mixed R)))=true := by
  have hlow : norm 10 (source R) 1=
      ([1,1,5,1] ++ ((norm 10 R 0).1 ++ [5,4,2,3,7,5,3,5]),0) := by
    simp [source,norm_append,norm,hlo,List.append_assoc]
  have hhigh : norm 10 (source R).reverse 0=
      ([5,2,4,8,4,1,3,5] ++ ((norm 10 R.reverse 1).1 ++ [0,4,1,1]),1) := by
    simp [source,List.reverse_append,norm_append,norm,hhi,List.append_assoc]
  have hf := frames_checked ⟨3,by decide⟩
  have hl : lowInlet 3=1 := congrArg Frame.lowIn hf
  have hh : highInlet 3 0=0 := congrArg Frame.highIn hf
  have hlh : lowHead 3 0=[2] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 3 1=[] := congrArg Frame.highLeft1 hf
  have hhr : highRight 3 0=[2] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 3 1 := of_decide_eq_true (congrArg Frame.prefix1 hf)
  have hs : suffixMatches 3 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 3=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 3=[4] := congrArg Frame.targetRight hf
  have hw : middleWindow 3 (source R)=target (mixed R) ++ [4] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [5,4,2,3,7,5,3,5,2]) (l₂' := [5,3,1,4,8,4,2,5,2])
      (show (norm 10 R 0).1.length=(norm 10 R.reverse 1).1.reverse.length by
        simp [norm_length])
    simpa [hlh,hhl,hhr,target,mixed,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ source R, x ≤ 18 := by
    intro x hx
    simp only [source,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hR x hx | decide
  apply (localEdge_iff_window_variable 3 (by decide) _ _ hQ).mpr
  change prefixMatches 3 (seamHigh 3 (source R)).2 ∧
    middleWindow 3 (source R)=targetMiddle 3 (target (mixed R)) ∧
    suffixMatches 3 (seamLow 3 (source R)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

private theorem reset_reverse_one (T : List Nat) (hT : ∀ x ∈ T, x≤18) :
    (norm 10 (resetMiddle T).reverse 1).2=0 := by
  have hc := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have hd : (norm 10 T.reverse 0).2/10=0 := by omega
  simp [resetMiddle,List.reverse_append,norm_append,norm,hd]

/-- The published reset supplies the low port; its leading zero also
forces the required actual reverse-one port. No carry premise remains. -/
theorem phase3_last10_reset_entry (T : List Nat) (hT : ∀ x ∈ T, x≤18) :
    (∀ x ∈ mixed (resetMiddle T), x≤18) ∧
    (mixed (resetMiddle T)).length=T.length+3 ∧
    mwedgeOK 10 (localEdge 3 (source (resetMiddle T))
      (target (mixed (resetMiddle T))))=true := by
  obtain ⟨hR,hlo,_,_,_,_⟩ := reset_middle_summary T hT
  refine ⟨(mixed_summary _).2,?_,?_⟩
  · rw [(mixed_summary _).1]
    simp [resetMiddle,Nat.add_assoc]
  · exact phase3_last10_entry _ hR hlo (reset_reverse_one T hT)

theorem phase3_last10_width18 (T : List Nat) (hT : ∀ x ∈ T, x≤18)
    (hlen : T.length=3) :
    (source (resetMiddle T)).length=18 ∧
    (target (mixed (resetMiddle T))).length=18 ∧
    mwedgeOK 10 (localEdge 3 (source (resetMiddle T))
      (target (mixed (resetMiddle T))))=true := by
  have he := (phase3_last10_reset_entry T hT).2.2
  have hw : (source (resetMiddle T)).length=18 := by
    simp [source,resetMiddle,hlen]
  exact ⟨hw,(accepted_width_eq 3 (by decide) _ _ he).trans hw,he⟩

#print axioms phase3_last10_entry
#print axioms phase3_last10_reset_entry
#print axioms phase3_last10_width18
end N76FlexibleCaps.PhaseThreeLastTen


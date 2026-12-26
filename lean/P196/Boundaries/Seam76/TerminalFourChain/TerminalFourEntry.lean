import P196.Boundaries.Seam76.PhaseFourEntry.FlexibleLeftEntry

namespace N76FlexibleCaps.TerminalFourRepair
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry N76FlexibleCaps.PhaseFourEntry
set_option Elab.async false
/-! A new terminal-four boundary calculation, adapted from the frozen
PhaseFourEntry phase6 proof. Its inner map is imported unchanged. -/
def fourSource (r : Nat) (T : List Nat) : List Nat := [7,9,r] ++ (T ++ [7,12,10,4])

/-- The variable left coefficient changes the attained first inner coefficient
to r+9. The earlier normalization method retains all original borders. -/
theorem phase6_terminal_four_entry (r : Nat) (T : List Nat) (hr : r≤8) (hT : ∀ x ∈ T,x≤18) :
    mwedgeOK 10 (localEdge 6 (fourSource r T)
      (incomingTail 16 5 (((r+9) :: innerWith r T) ++ [10,4])))=true := by
  let c := (norm 10 T 0).2
  let e := (norm 10 T.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have h7d : (7+c)/10=0 := by omega
  have h7m : (7+c)%10=7+c := by omega
  have h1d : (r+e)/10=0 := by omega
  have h1m : (r+e)%10=r+e := by omega
  have rd : r/10=0 := by omega
  have rm : r%10=r := by omega
  have hlow : norm 10 (fourSource r T) 0=
      ([7,9,r] ++ ((norm 10 T 0).1 ++ [7+c,2,1,5]),0) := by
    simp [fourSource,norm_append,norm,c,h7d,h7m,rd,rm]
  have hhigh : norm 10 (fourSource r T).reverse 1=
      ([5,0,3,8] ++ ((norm 10 T.reverse 0).1 ++ [r+e,9,7]),0) := by
    simp [fourSource,List.reverse_append,norm_append,norm,e,h1d,h1m,List.append_assoc]
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh : lowHead 6 0=[0] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhr : highRight 6 0=[] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 6 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 6 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hw : middleWindow 6 (fourSource r T)=
      [8,16,r+9] ++ (innerWith r T ++ [10,4,5,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [2,1,5,0]) (l₂' := [8,3,0,5])
      (show ((norm 10 T 0).1 ++ [7+c]).length=
        ((r+e) :: (norm 10 T.reverse 0).1.reverse).length by simp [norm_length])
    simpa [hlh,hhl,hhr,innerWith,c,e,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ fourSource r T,x≤18 := by
    intro x hx
    simp only [fourSource,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl
    all_goals first | exact hT x hx | omega
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (fourSource r T)).2 ∧
    middleWindow 6 (fourSource r T)=targetMiddle 6 (incomingTail 16 5 (((r+9)::innerWith r T)++[10,4])) ∧
    suffixMatches 6 (seamLow 6 (fourSource r T)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,incomingTail,List.append_assoc] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms phase6_terminal_four_entry
end N76FlexibleCaps.TerminalFourRepair

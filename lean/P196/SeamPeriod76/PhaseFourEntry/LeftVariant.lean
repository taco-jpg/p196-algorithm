import P196.SeamPeriod76.TerminalFiveTenEdgeChain.HighPorts

namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

/-- These two left prefixes preserve the entire original phase6 window,
including both actual exit carries and every discarded border. -/
theorem phase6_left_variant (S Z : List Nat) (hS : ∀ x ∈ S,x≤18)
    (ha : mwedgeOK 10 (localEdge 6 ([7,18,1] ++ S) Z)=true) :
    mwedgeOK 10 (localEdge 6 ([7,9,1] ++ S) Z)=true := by
  let e := (norm 10 S.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) S.reverse 1
    (fun x hx => hS x (List.mem_reverse.mp hx)) (by decide)
  have ed : (1+e)/10=0 := by omega
  have em : (1+e)%10=1+e := by omega
  have hla : norm 10 ([7,18,1] ++ S) 0=
      ([7,8,2] ++ (norm 10 S 0).1,(norm 10 S 0).2) := by simp [norm_append,norm]
  have hlb : norm 10 ([7,9,1] ++ S) 0=
      ([7,9,1] ++ (norm 10 S 0).1,(norm 10 S 0).2) := by simp [norm_append,norm]
  have hha : norm 10 ([7,18,1] ++ S).reverse 1=
      ((norm 10 S.reverse 1).1 ++ [1+e,8,8],0) := by
    simp [List.reverse_append,norm_append,norm,e,ed,em]
  have hhb : norm 10 ([7,9,1] ++ S).reverse 1=
      ((norm 10 S.reverse 1).1 ++ [1+e,9,7],0) := by
    simp [List.reverse_append,norm_append,norm,e,ed,em]
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hw : middleWindow 6 ([7,9,1] ++ S)=middleWindow 6 ([7,18,1] ++ S) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hla,hlb,hha,hhb,Prod.fst,Prod.snd]
    simp [hhl,List.reverse_append,List.append_assoc]
  have hb : ∀ x ∈ [7,9,1] ++ S,x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    all_goals first | exact hS x hx | decide
  have hab : ∀ x ∈ [7,18,1] ++ S,x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    all_goals first | exact hS x hx | decide
  have hold := (localEdge_iff_window_variable 6 (by decide) _ _ hab).mp ha
  change prefixMatches 6 (seamHigh 6 ([7,18,1] ++ S)).2 ∧
    middleWindow 6 ([7,18,1] ++ S)=targetMiddle 6 Z ∧
    suffixMatches 6 (seamLow 6 ([7,18,1] ++ S)).2 at hold
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hb).mpr
  change prefixMatches 6 (seamHigh 6 ([7,9,1] ++ S)).2 ∧
    middleWindow 6 ([7,9,1] ++ S)=targetMiddle 6 Z ∧
    suffixMatches 6 (seamLow 6 ([7,9,1] ++ S)).2
  refine ⟨?_,hw.trans hold.2.1,?_⟩
  · simpa only [seamHigh,hh,hha,hhb,Prod.snd] using hold.1
  · simpa only [seamLow,hl,hla,hlb,Prod.snd] using hold.2.2

def lowNineSource (T : List Nat) : List Nat := [7,9,1] ++ (T ++ [7,12,10,13])

theorem phase6_low_nine_entry (T : List Nat) (hT : ∀ x ∈ T,x≤18) :
    mwedgeOK 10 (localEdge 6 (lowNineSource T)
      (incomingTail 16 5 ((10 :: inner T) ++ [10,4])))=true := by
  have hb : ∀ x ∈ T ++ [7,12,10,13],x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl
    all_goals first | exact hT x hx | decide
  exact phase6_left_variant _ _ hb (phase6_high_entry T hT)

#print axioms phase6_left_variant
#print axioms phase6_low_nine_entry
end N76FlexibleCaps.PhaseFourEntry

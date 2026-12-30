import P196.SeamPeriod76.TerminalFiveTenEdgeChain.HighTailEntry

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def highPredecessor (R : List Nat) : List Nat := [3,9,0] ++ (R ++ [13,5,15,6])

theorem phase5_high_supply (R : List Nat) (hR : ∀ x ∈ R,x≤18)
    (hlo : (norm 10 R 0).2=1) (hhi : (norm 10 R.reverse 1).2=1) :
    mwedgeOK 10 (localEdge 5 (highPredecessor R) (highSource (mixed R)))=true := by
  have hlow : norm 10 (highPredecessor R) 1=
      ([4,9,0] ++ ((norm 10 R 0).1 ++ [4,6,5,7]),0) := by
    simp [highPredecessor,norm_append,norm,hlo]
  have hhigh : norm 10 (highPredecessor R).reverse 0=
      ([6,5,6,3] ++ ((norm 10 R.reverse 1).1 ++ [1,9,3]),0) := by
    simp [highPredecessor,List.reverse_append,norm_append,norm,hhi,List.append_assoc]
  have hf := frames_checked ⟨5,by decide⟩
  have hl : lowInlet 5=1 := congrArg Frame.lowIn hf
  have hh : highInlet 5 0=0 := congrArg Frame.highIn hf
  have hlh : lowHead 5 0=[5] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 5 0=[] := congrArg Frame.highLeft0 hf
  have hhr : highRight 5 0=[5] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 5 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 5 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 5=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 5=[10] := congrArg Frame.targetRight hf
  have hw : middleWindow 5 (highPredecessor R)=highSource (mixed R) ++ [10] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4,6,5,7,5]) (l₂' := [3,6,5,6,5])
      (show (norm 10 R 0).1.length=(norm 10 R.reverse 1).1.reverse.length by simp [norm_length])
    simpa [hlh,hhl,hhr,highSource,mixed,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ highPredecessor R,x≤18 := by
    intro x hx
    simp only [highPredecessor,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl
    all_goals first | exact hR x hx | decide
  apply (localEdge_iff_window_variable 5 (by decide) _ _ hQ).mpr
  change prefixMatches 5 (seamHigh 5 (highPredecessor R)).2 ∧
    middleWindow 5 (highPredecessor R)=targetMiddle 5 (highSource (mixed R)) ∧
    suffixMatches 5 (seamLow 5 (highPredecessor R)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms phase5_high_supply
end N76FlexibleCaps.TerminalFiveEntry

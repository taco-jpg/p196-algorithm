import P196.Boundaries.Seam76.TerminalFiveEntry.TerminalFivePorts

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def highSource (T : List Nat) : List Nat := [7,18,1] ++ (T ++ [7,12,10,13])

/-- A different actual phase6 source has the same complete successor.
Its low exit1 is retained in the full right-border calculation. -/
theorem phase6_high_entry (T : List Nat) (hT : ∀ x ∈ T,x≤18) :
    mwedgeOK 10 (localEdge 6 (highSource T)
      (incomingTail 16 5 ((10 :: inner T) ++ [10,4])))=true := by
  let c := (norm 10 T 0).2
  let e := (norm 10 T.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have h7d : (7+c)/10=0 := by omega
  have h7m : (7+c)%10=7+c := by omega
  have h1d : (1+e)/10=0 := by omega
  have h1m : (1+e)%10=1+e := by omega
  have hlow : norm 10 (highSource T) 0=
      ([7,8,2] ++ ((norm 10 T 0).1 ++ [7+c,2,1,4]),1) := by
    simp [highSource,norm_append,norm,c,h7d,h7m]
  have hhigh : norm 10 (highSource T).reverse 1=
      ([4,1,3,8] ++ ((norm 10 T.reverse 0).1 ++ [1+e,8,8]),0) := by
    simp [highSource,List.reverse_append,norm_append,norm,e,h1d,h1m,List.append_assoc]
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh : lowHead 6 1=[1] := congrArg Frame.lowHead1 hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhr : highRight 6 1=[] := congrArg Frame.highRight1 hf
  have hp : prefixMatches 6 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 6 1 := of_decide_eq_true (congrArg Frame.suffix1 hf)
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hw : middleWindow 6 (highSource T)=
      [8,16,10] ++ (inner T ++ [10,4,5,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [2,1,4,1]) (l₂' := [8,3,1,4])
      (show ((norm 10 T 0).1 ++ [7+c]).length=
        ((1+e) :: (norm 10 T.reverse 0).1.reverse).length by simp [norm_length])
    simpa [hlh,hhl,hhr,inner,c,e,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ highSource T,x≤18 := by
    intro x hx
    simp only [highSource,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl
    all_goals first | exact hT x hx | decide
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (highSource T)).2 ∧
    middleWindow 6 (highSource T)=targetMiddle 6 (incomingTail 16 5 ((10::inner T)++[10,4])) ∧
    suffixMatches 6 (seamLow 6 (highSource T)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,incomingTail,List.append_assoc] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms phase6_high_entry
end N76FlexibleCaps.TerminalFiveEntry

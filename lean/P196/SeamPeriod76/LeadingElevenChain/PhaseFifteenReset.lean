import P196.SeamPeriod76.TerminalFiveTenEdgeChain.PhaseFourteenTailTen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

def fifteenResetOut (A : List Nat) : List Nat :=
  [0,1+(norm 10 A.reverse 0).2] ++
    List.zipWith (· + ·) ((norm 10 A 1).1 ++ [5+(norm 10 A 1).2])
      ((norm 10 A.reverse 0).1.reverse ++ [5])

/-- The source prefix [11,9,10] forces the actual inward high carry1 through9,
then high exit1. The full window discards exactly3 at the moving left cut. -/
theorem phase15_reset_11910_accepted (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    mwedgeOK 10 (localEdge 15 ([11,9,10] ++ A) (fifteenResetOut A))=true := by
  let e := (norm 10 A.reverse 0).2
  let c := (norm 10 A 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hc : c≤1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have ed : (10+e)/10=1 := by omega
  have em : (10+e)%10=e := by omega
  have hlo : norm 10 ([11,9,10] ++ A) 0=
      ([1,0,1] ++ (norm 10 A 1).1,c) := rfl
  have hhi : norm 10 ([11,9,10] ++ A).reverse 0=
      ((norm 10 A.reverse 0).1 ++ [e,0,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 0).1 ++ (norm 10 [10,9,11] e).1,
      (norm 10 [10,9,11] e).2)=_
    simp [norm,ed,em]
  have hf := frames_checked ⟨15,by decide⟩
  have hl : lowInlet 15=0 := congrArg Frame.lowIn hf
  have hi : highInlet 15 0=0 := congrArg Frame.highIn hf
  have hp : prefixMatches 15 1 := of_decide_eq_true (congrArg Frame.prefix1 hf)
  have hhl : highLeft 15 1=[] := congrArg Frame.highLeft1 hf
  have htl : targetLeft 15=[3] := congrArg Frame.targetLeft hf
  have htr : targetRight 15=[] := congrArg Frame.targetRight hf
  have c01 : c=0 ∨ c=1 := by omega
  have hhead : lowHead 15 c=[5+c] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.lowHead0 hf
    · simpa only [h1] using congrArg Frame.lowHead1 hf
  have hright : highRight 15 c=[5] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highRight0 hf
    · simpa only [h1] using congrArg Frame.highRight1 hf
  have hs0 : suffixMatches 15 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have hs1 : suffixMatches 15 1 := of_decide_eq_true (congrArg Frame.suffix1 hf)
  have hs : suffixMatches 15 c := by
    rcases c01 with h0 | h1
    · simpa only [h0] using hs0
    · simpa only [h1] using hs1
  have hQ : ∀ x ∈ [11,9,10] ++ A, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · exact hA x hx
  have hw : middleWindow 15 ([11,9,10] ++ A)=3 :: fifteenResetOut A := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi]
    rw [hlo,hhi]
    simp [hhl,hhead,hright,fifteenResetOut,e,c,List.reverse_append,List.append_assoc]
  apply (localEdge_iff_window_variable 15 (by decide) _ _ hQ).mpr
  change prefixMatches 15 (seamHigh 15 ([11,9,10] ++ A)).2 ∧
    middleWindow 15 ([11,9,10] ++ A)=targetMiddle 15 (fifteenResetOut A) ∧
    suffixMatches 15 (seamLow 15 ([11,9,10] ++ A)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hi,hhi,Prod.snd] using hp
  · simpa only [targetMiddle,htl,htr,List.append_nil,List.cons_append,List.nil_append] using hw
  · simpa only [seamLow,hl,hlo,Prod.snd] using hs

#print axioms phase15_reset_11910_accepted

end N76FlexibleCaps

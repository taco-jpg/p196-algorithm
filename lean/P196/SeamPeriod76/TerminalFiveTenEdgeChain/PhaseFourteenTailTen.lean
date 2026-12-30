import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFiveNinePropagation

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-! The complete-window argument follows the phase8 terminal10 construction,
but uses the actual phase14 inlet0 on the high side, inlet0 on the low side,
and its different left coefficient and discarded final coefficient5. -/

def fourteenTailTenOut (A : List Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 A 0).1 ++ [(norm 10 A 0).2])
    ((7+(norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse)

/-- Terminal10 supplies the actual phase14 right border for every bounded
middle. Both actual high exits satisfy its left border. -/
theorem phase14_tail10_accepted (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    mwedgeOK 10 (localEdge 14 (A ++ [10]) (fourteenTailTenOut A))=true := by
  have hc := norm_carry_le_one 10 (by decide) A 0 hA (by decide)
  have hr := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (A ++ [10]) 0 =
      ((norm 10 A 0).1 ++ [(norm 10 A 0).2],1) := by
    have hd : (10+(norm 10 A 0).2)/10=1 := by omega
    have hm : (10+(norm 10 A 0).2)%10=(norm 10 A 0).2 := by omega
    rw [norm_append]
    simp [norm,hd,hm]
  have hhigh : norm 10 (A ++ [10]).reverse 0 =
      (0 :: (norm 10 A.reverse 1).1,(norm 10 A.reverse 1).2) := by
    simp [List.reverse_append,norm_append,norm]
  have hfr := frames_checked ⟨14,by decide⟩
  have hl : lowInlet 14=0 := congrArg Frame.lowIn hfr
  have hh : highInlet 14 0=0 := congrArg Frame.highIn hfr
  have hlh : lowHead 14 1=[5] := congrArg Frame.lowHead1 hfr
  have hhl0 : highLeft 14 0=[7] := congrArg Frame.highLeft0 hfr
  have hhl1 : highLeft 14 1=[8] := congrArg Frame.highLeft1 hfr
  have hhr : highRight 14 1=[] := congrArg Frame.highRight1 hfr
  have hp0 : prefixMatches 14 0 := of_decide_eq_true (congrArg Frame.prefix0 hfr)
  have hp1 : prefixMatches 14 1 := of_decide_eq_true (congrArg Frame.prefix1 hfr)
  have hs : suffixMatches 14 1 := of_decide_eq_true (congrArg Frame.suffix1 hfr)
  have htl : targetLeft 14=[] := congrArg Frame.targetLeft hfr
  have htr : targetRight 14=[5] := congrArg Frame.targetRight hfr
  have hr01 : (norm 10 A.reverse 1).2=0 ∨ (norm 10 A.reverse 1).2=1 := by omega
  have hleft : highLeft 14 (norm 10 A.reverse 1).2=[7+(norm 10 A.reverse 1).2] := by
    rcases hr01 with hr0 | hr1
    · simp only [hr0,hhl0]
    · simp only [hr1,hhl1]
  have hp : prefixMatches 14 (norm 10 A.reverse 1).2 := by
    rcases hr01 with hr0 | hr1
    · simpa only [hr0] using hp0
    · simpa only [hr1] using hp1
  have hQ : ∀ x ∈ A ++ [10], x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  have hlen : ((norm 10 A 0).1 ++ [(norm 10 A 0).2]).length =
      ((7+(norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse).length := by
    simp [norm_length]
  have hw : middleWindow 14 (A ++ [10])=fourteenTailTenOut A ++ [5] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd,
      hlh,hleft,hhr,List.append_nil,List.reverse_cons,List.cons_append]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [5]) (l₂' := [0]) hlen
    simpa [fourteenTailTenOut,List.append_assoc] using hz
  apply (localEdge_iff_window_variable 14 (by decide) _ _ hQ).mpr
  change prefixMatches 14 (seamHigh 14 (A ++ [10])).2 ∧
    middleWindow 14 (A ++ [10])=targetMiddle 14 (fourteenTailTenOut A) ∧
    suffixMatches 14 (seamLow 14 (A ++ [10])).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa only [targetMiddle,htl,htr,List.nil_append] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms phase14_tail10_accepted

end N76FlexibleCaps

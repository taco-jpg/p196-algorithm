import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFiveCarryCoupling

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

def oddThirteenOut (Q : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 Q 0).1 (norm 10 Q.reverse 0).1.reverse

/-- Small source endpoints supply both actual zero exits at phase13.
The complete discarded coefficient4 remains in the original-window proof. -/
theorem phase13_small_head_tail_accepted (h z : Nat) (D : List Nat)
    (hh : h≤8) (hz : z≤8) (hD : ∀ x ∈ D, x≤18) :
    mwedgeOK 10 (localEdge 13 (h :: (D ++ [z]))
      (oddThirteenOut (h :: (D ++ [z]))))=true := by
  let Q := h :: (D ++ [z])
  have hQ : ∀ x ∈ Q, x≤18 := by
    intro x hx
    simp only [Q,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact hD x hx
    · omega
  have hL : ∀ x ∈ h :: D, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hD x hx
  have hR : ∀ x ∈ z :: D.reverse, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hD x (List.mem_reverse.mp hx)
  have cl := norm_carry_le_one 10 (by decide) (h :: D) 0 hL (by decide)
  have cr := norm_carry_le_one 10 (by decide) (z :: D.reverse) 0 hR (by decide)
  have hlo : (norm 10 Q 0).2=0 := by
    change (norm 10 ((h :: D) ++ [z]) 0).2=0
    rw [norm_append]
    change (z+(norm 10 (h :: D) 0).2)/10=0
    omega
  have hhi : (norm 10 Q.reverse 0).2=0 := by
    rw [show Q.reverse=(z :: D.reverse) ++ [h] by simp [Q,List.reverse_append]]
    rw [norm_append]
    change (h+(norm 10 (z :: D.reverse) 0).2)/10=0
    omega
  have hf := frames_checked ⟨13,by decide⟩
  have hl : lowInlet 13=0 := congrArg Frame.lowIn hf
  have hr : highInlet 13 0=0 := congrArg Frame.highIn hf
  have hlh : lowHead 13 0=[2] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 13 0=[] := congrArg Frame.highLeft0 hf
  have hhr : highRight 13 0=[2] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 13 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 13 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 13=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 13=[4] := congrArg Frame.targetRight hf
  have hlen : (norm 10 Q 0).1.length=(norm 10 Q.reverse 0).1.reverse.length := by
    simp [norm_length]
  have hw : middleWindow 13 Q=oddThirteenOut Q ++ [4] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hr,hlo,hhi,hlh,hhl,hhr,List.nil_append]
    rw [List.zipWith_append hlen]
    rfl
  apply (localEdge_iff_window_variable 13 (by decide) Q _ hQ).mpr
  change prefixMatches 13 (seamHigh 13 Q).2 ∧
    middleWindow 13 Q=targetMiddle 13 (oddThirteenOut Q) ∧
    suffixMatches 13 (seamLow 13 Q).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hr,hhi] using hp
  · simpa only [targetMiddle,htl,htr,List.nil_append] using hw
  · simpa only [seamLow,hl,hlo] using hs

#print axioms phase13_small_head_tail_accepted

end N76FlexibleCaps

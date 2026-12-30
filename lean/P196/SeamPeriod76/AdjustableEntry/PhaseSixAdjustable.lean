import P196.SeamPeriod76.AdjustableEntry.PhaseFiveEntry
import P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseSevenTail

namespace N76FlexibleCaps.AdjustableEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def bridgeMiddle (P : List Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 P 1).1 ++ [(norm 10 P 1).2])
    (((18+(norm 10 P.reverse 0).2)%10) :: (norm 10 P.reverse 0).1.reverse)

theorem bridge_middle_bounds (P : List Nat) (hP : ∀ x ∈ P, x ≤ 18) :
    (bridgeMiddle P).length=P.length+1 ∧ (∀ x ∈ bridgeMiddle P, x ≤ 18) := by
  refine ⟨by simp [bridgeMiddle,norm_length],?_⟩
  have hc := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  have hl : ∀ x ∈ (norm 10 P 1).1 ++ [(norm 10 P 1).2], x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) P 1 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hh : ∀ x ∈ ((18+(norm 10 P.reverse 0).2)%10) :: (norm 10 P.reverse 0).1.reverse, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) P.reverse 0 x (List.mem_reverse.mp hx)
  intro x hx
  change x ∈ List.zipWith (· + ·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hh b hb
  change a+b=x at hx
  omega

/-- A trailing zero preserves the adjustable inner cap as the final
coefficient of the actual next middle. The next whole terminal is v+4. -/
theorem phase6_adjustable_entry (v : Nat) (P : List Nat) (hv : v ≤ 8)
    (hP : ∀ x ∈ P, x ≤ 18) :
    mwedgeOK 10 (localEdge 6 (word 7 1 8 v 4 (P ++ [0]))
      (incomingTail 16 (v+4) (bridgeMiddle P ++ [v]))) = true := by
  have hM : ∀ x ∈ P ++ [0], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hP x hx
    · have := List.mem_singleton.mp hx
      omega
  let L := (norm 10 P 1).1
  let c := (norm 10 P 1).2
  let H := (norm 10 P.reverse 0).1.reverse
  let e := (18+(norm 10 P.reverse 0).2)%10
  let X := L ++ [c]
  let Y := e :: H
  have hX : X.length=P.length+1 := by simp [X,L,norm_length]
  have hY : Y.length=P.length+1 := by simp [Y,H,norm_length]
  have hc : c≤1 := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  have hlowM : norm 10 (P ++ [0]) 1=(L ++ [c],0) := by
    have hd : c/10=0 := by omega
    have hm : c%10=c := by omega
    rw [norm_append]
    change (L ++ [(0+c)%10],(0+c)/10)=_
    simp only [Nat.zero_add,hd,hm]
  have hhighM : norm 10 (P ++ [0]).reverse 0=
      (0 :: (norm 10 P.reverse 0).1,(norm 10 P.reverse 0).2) := by
    simp [List.reverse_append,norm_append,norm]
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
  have hlow := low_norm 7 1 8 v 4 0 (P ++ [0]) (by decide) (by decide)
    (by decide) hv (by decide) (by decide) hM
  have hhigh := high_norm 7 1 8 v 4 1 (P ++ [0]) (by decide)
    (by decide) hv (by decide) hM
  rw [hlowM] at hlow
  rw [hhighM] at hhigh
  have hwindow : middleWindow 6 (word 7 1 8 v 4 (P ++ [0]))=
      [8,16] ++ (bridgeMiddle P ++ [v,v+4,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [v,4,0]) (l₂' := [0,v,5]) (hX.trans hY.symm)
    simpa [hlh,hhl,hhr,X,Y,L,H,c,e,bridgeMiddle,List.reverse_append,
      List.append_assoc,Nat.add_comm] using hz
  have hQ : ∀ x ∈ word 7 1 8 v 4 (P ++ [0]), x≤18 :=
    word_bound 7 1 8 v 4 (P ++ [0]) (by decide) (by decide)
      (by decide) hv (by decide) hM
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (word 7 1 8 v 4 (P ++ [0]))).2 ∧
    middleWindow 6 (word 7 1 8 v 4 (P ++ [0]))=
      targetMiddle 6 (incomingTail 16 (v+4) (bridgeMiddle P ++ [v])) ∧
    suffixMatches 6 (seamLow 6 (word 7 1 8 v 4 (P ++ [0]))).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,incomingTail,List.append_assoc] using hwindow
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms bridge_middle_bounds
#print axioms phase6_adjustable_entry
end N76FlexibleCaps.AdjustableEntry

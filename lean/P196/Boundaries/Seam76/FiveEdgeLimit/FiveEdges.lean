import P196.Boundaries.Seam76.FiveEdgeLimit.PhaseTen

/-! A trailing zero in the free phase6 middle forces the phase7 middle to
end in one. This supplies the actual suffix needed for the phase10 edge. -/
namespace N76FlexibleCaps.FiveBridge

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- Reuse the accepted phase6 bridge, then recover its complete middle
from the actual window. No independently chosen successor is inserted. -/
theorem phase6_zero_tail_bridge (P : List Nat) (hP : ∀ x ∈ P, x ≤ 18) :
    ∃ A : List Nat, A.length = P.length + 1 ∧ (∀ x ∈ A, x ≤ 18) ∧
      mwedgeOK 10 (localEdge 6 (repairedSource (P ++ [0]))
        (incomingTail 16 5 (A ++ [1]))) = true := by
  have hM : ∀ x ∈ P ++ [0], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hP x hx
    · have := List.mem_singleton.mp hx
      omega
  obtain ⟨K,hK,hKb,h6⟩ := phase6_tail1_bridge (P ++ [0]) hM
  let L := (norm 10 P 1).1
  let c := (norm 10 P 1).2
  let H := (norm 10 P.reverse 0).1.reverse
  let e := (18 + (norm 10 P.reverse 0).2) % 10
  let X := L ++ [c]
  let Y := e :: H
  let A := List.zipWith (· + ·) X Y
  have hX : X.length = P.length + 1 := by simp [X,L,norm_length]
  have hY : Y.length = P.length + 1 := by simp [Y,H,norm_length]
  have hA : A.length = P.length + 1 := by
    simp only [A,List.length_zipWith,hX,hY,Nat.min_self]
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  have hlowM : norm 10 (P ++ [0]) 1 = (L ++ [c],0) := by
    have hd : c/10=0 := by omega
    have hm : c%10=c := by omega
    rw [norm_append]
    change (L ++ [(0+c)%10],(0+c)/10)=_
    simp only [Nat.zero_add,hd,hm]
  have hhighM : norm 10 (P ++ [0]).reverse 0 =
      (0 :: (norm 10 P.reverse 0).1,(norm 10 P.reverse 0).2) := by
    simp [List.reverse_append,norm_append,norm]
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh : lowHead 6 0=[0] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhr : highRight 6 0=[] := congrArg Frame.highRight0 hf
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hlow := low_norm 7 1 8 1 4 0 (P ++ [0]) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hM
  have hhigh := high_norm 7 1 8 1 4 1 (P ++ [0]) (by decide)
    (by decide) (by decide) (by decide) hM
  rw [hlowM] at hlow
  rw [hhighM] at hhigh
  have hwindow : middleWindow 6 (repairedSource (P ++ [0])) =
      [8,16] ++ (A ++ [1,5,5]) := by
    unfold middleWindow middleOut
    simp only [repairedSource,seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [1,4,0]) (l₂' := [0,1,5]) (hX.trans hY.symm)
    simpa [hlh,hhl,hhr,X,Y,L,H,c,e,A,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ repairedSource (P ++ [0]), x ≤ 18 :=
    word_bound 7 1 8 1 4 (P ++ [0]) (by decide) (by decide)
      (by decide) (by decide) (by decide) hM
  have hOld := ((localEdge_iff_window_variable 6 (by decide) _ _ hQ).mp h6).2.1
  change middleWindow 6 (repairedSource (P ++ [0])) =
    targetMiddle 6 (incomingTail 16 5 K) at hOld
  rw [hwindow,targetMiddle,htl,htr,incomingTail] at hOld
  have hEq : [8,16] ++ ((A ++ [1]) ++ [5,5]) = [8,16] ++ (K ++ [5,5]) := by
    simpa only [List.nil_append,List.append_assoc,List.cons_append] using hOld
  have hAK : A ++ [1] = K := List.append_cancel_right (List.append_cancel_left hEq)
  refine ⟨A,hA,?_,?_⟩
  · intro x hx
    apply hKb x
    rw [← hAK]
    exact List.mem_append_left _ hx
  · simpa only [hAK] using h6

/-- The refined source has five consecutive original transitions. -/
theorem five_original_edges (P : List Nat) (hP : ∀ x ∈ P, x ≤ 18) :
    ∃ A : List Nat, A.length = P.length + 1 ∧ (∀ x ∈ A, x ≤ 18) ∧
      mwedgeOK 10 (localEdge 6 (repairedSource (P ++ [0]))
        (incomingTail 16 5 (A ++ [1]))) = true ∧
      mwedgeOK 10 (localEdge 7 (incomingTail 16 5 (A ++ [1]))
        (tailOut 16 5 (A ++ [1]))) = true ∧
      mwedgeOK 10 (localEdge 8 (tailOut 16 5 (A ++ [1]))
        (tailTenOut (tailOutCore 16 5 (A ++ [1])))) = true ∧
      mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 5 (A ++ [1])))
        (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))))) = true ∧
      mwedgeOK 10 (localEdge 10 (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))))
        (nextSeam 10 (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))))) = true := by
  obtain ⟨A,hA,hAb,h6⟩ := phase6_zero_tail_bridge P hP
  have hK : ∀ x ∈ A ++ [1], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hAb x hx
    · have := List.mem_singleton.mp hx
      omega
  exact ⟨A,hA,hAb,h6,phase7_tail_accepted 16 5 (A ++ [1])
    (by decide) (by decide) (by decide) hK,
    phase8_after_tail 16 5 (A ++ [1]) (by decide) hK,
    phase9_after_tail5 (A ++ [1]) hK,phase10_after_mid1 A hAb⟩

/-- A length13 free middle gives six actual width18 words. -/
theorem five_edges_width18 (P : List Nat) (hP : ∀ x ∈ P, x ≤ 18)
    (hlen : P.length = 13) :
    ∃ A : List Nat,
      mwedgeOK 10 (localEdge 6 (repairedSource (P ++ [0]))
        (incomingTail 16 5 (A ++ [1]))) = true ∧
      mwedgeOK 10 (localEdge 7 (incomingTail 16 5 (A ++ [1]))
        (tailOut 16 5 (A ++ [1]))) = true ∧
      mwedgeOK 10 (localEdge 8 (tailOut 16 5 (A ++ [1]))
        (tailTenOut (tailOutCore 16 5 (A ++ [1])))) = true ∧
      mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 5 (A ++ [1])))
        (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))))) = true ∧
      mwedgeOK 10 (localEdge 10 (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))))
        (nextSeam 10 (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))))) = true ∧
      (repairedSource (P ++ [0])).length = 18 ∧
      (incomingTail 16 5 (A ++ [1])).length = 18 ∧
      (tailOut 16 5 (A ++ [1])).length = 18 ∧
      (tailTenOut (tailOutCore 16 5 (A ++ [1]))).length = 18 ∧
      (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))).length = 18 ∧
      (nextSeam 10 (oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))))).length = 18 := by
  obtain ⟨A,hA,hAb,h6,h7,h8,h9,h10⟩ := five_original_edges P hP
  have w6 : (repairedSource (P ++ [0])).length = 18 := by
    simp [repairedSource,word_length,hlen]
  have w7 := (accepted_width_eq 6 (by decide) _ _ h6).trans w6
  have w8 := (accepted_width_eq 7 (by decide) _ _ h7).trans w7
  have w9 := (accepted_width_eq 8 (by decide) _ _ h8).trans w8
  have w10 := (accepted_width_eq 9 (by decide) _ _ h9).trans w9
  have w11 := (accepted_width_eq 10 (by decide) _ _ h10).trans w10
  exact ⟨A,h6,h7,h8,h9,h10,w6,w7,w8,w9,w10,w11⟩

#print axioms phase6_zero_tail_bridge
#print axioms five_original_edges
#print axioms five_edges_width18

end N76FlexibleCaps.FiveBridge

import P196.Boundaries.Seam76.FiveEdgeLimit.PhaseTen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The original stationary odd border at phase11 cannot accept a source
with a final coefficient at least10. Boundedness follows from acceptance. -/
theorem phase11_large_tail_impossible (B Z : List Nat) (y : Nat)
    (hy : 10 ≤ y) : mwedgeOK 10 (localEdge 11 (B ++ [y]) Z) ≠ true := by
  intro he
  have hb := ((accepted_iff_nextSeam 11 (by decide) _ _).mp he).1.1
  have hB : ∀ x ∈ B, x ≤ 18 := by
    intro x hx
    exact hb x (List.mem_append_left _ hx)
  have hyb : y ≤ 18 := hb y (by simp)
  have h := frames_checked ⟨11,by decide⟩
  have hl : lowInlet 11=1 := congrArg Frame.lowIn h
  have hlh : lowHead 11 1=[6] := congrArg Frame.lowHead1 h
  have hhr : highRight 11 1=[5] := congrArg Frame.highRight1 h
  have hhl0 : highLeft 11 0=[] := congrArg Frame.highLeft0 h
  have hhl1 : highLeft 11 1=[] := congrArg Frame.highLeft1 h
  have htl : targetLeft 11=[] := congrArg Frame.targetLeft h
  have htr : targetRight 11=[10] := congrArg Frame.targetRight h
  have hc := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hd : (y+(norm 10 B 1).2)/10=1 := by omega
  have hlo : (seamLow 11 (B ++ [y])).2=1 := by
    unfold seamLow
    rw [hl,norm_append]
    change (y+(norm 10 B 1).2)/10=1
    exact hd
  have hhi := seamHigh_exit_le 11 (B ++ [y]) hb
  have hc01 : (seamHigh 11 (B ++ [y])).2=0 ∨ (seamHigh 11 (B ++ [y])).2=1 := by omega
  have hleft : highLeft 11 (seamHigh 11 (B ++ [y])).2=[] := by
    rcases hc01 with hc | hc
    · simpa only [hc] using hhl0
    · simpa only [hc] using hhl1
  have hw := ((localEdge_iff_window_variable 11 (by decide) _ _ hb).mp he).2.1
  unfold middleOut targetMiddle at hw
  rw [hlo,hlh,hhr,hleft,htl,htr] at hw
  simp only [List.nil_append] at hw
  rw [List.zipWith_append (by simp [seamLow_length,seamHigh_length])] at hw
  have ht := congrArg List.getLast? hw
  simp at ht

/-- This adjacent pair forces the actual phase10 successor to end in10..14.
The complete successor is retained, with no assumed phase11 acceptance. -/
theorem phase10_pair_high_tail (D : List Nat) (x : Nat)
    (hD : ∀ v ∈ D, v ≤ 18) (hx0 : 6 ≤ x) (hx1 : x ≤ 9) :
    ∃ B y, 10 ≤ y ∧ y ≤ 14 ∧
      nextSeam 10 (D ++ [x,4]) = B ++ [y] := by
  let c := (norm 10 D 0).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have hb : ∀ v ∈ D ++ [x], v ≤ 18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hD v hv
    · have := List.mem_singleton.mp hv
      omega
  have he := phase10_tail4_accepted (D ++ [x]) hb
  have hn := ((accepted_iff_nextSeam 10 (by decide) _ _).mp he).2.symm
  have hhigh : norm 10 (D ++ [x]).reverse 0 =
      (x :: (norm 10 D.reverse 0).1,(norm 10 D.reverse 0).2) := by
    have hd : x/10=0 := by omega
    have hm : x%10=x := by omega
    simp [List.reverse_append,norm_append,norm,hd,hm]
  have hlow : norm 10 (D ++ [x]) 0 =
      ((norm 10 D 0).1 ++ [(x+c)%10],(x+c)/10) := by
    rw [norm_append]
    rfl
  let L := (norm 10 D 0).1 ++ [(x+c)%10]
  let H := (6+(norm 10 D.reverse 0).2) :: (norm 10 D.reverse 0).1.reverse
  let B := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hf : tailFourOut (D ++ [x]) = B ++ [4+(x+c)/10+x] := by
    unfold tailFourOut
    rw [hlow,hhigh]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4+(x+c)/10]) (l₂' := [x]) hlen
    simpa [L,H,B,List.append_assoc] using hz
  refine ⟨B,4+(x+c)/10+x,by omega,by omega,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hn.trans hf

theorem phase10_pair_cannot_continue11 (D Z : List Nat) (x : Nat)
    (hD : ∀ v ∈ D, v ≤ 18) (hx0 : 6 ≤ x) (hx1 : x ≤ 9) :
    mwedgeOK 10 (localEdge 11 (nextSeam 10 (D ++ [x,4])) Z) ≠ true := by
  obtain ⟨B,y,hy0,hy1,hform⟩ := phase10_pair_high_tail D x hD hx0 hx1
  rw [hform]
  exact phase11_large_tail_impossible B Z y hy0

#print axioms phase11_large_tail_impossible
#print axioms phase10_pair_high_tail
#print axioms phase10_pair_cannot_continue11

end N76FlexibleCaps
